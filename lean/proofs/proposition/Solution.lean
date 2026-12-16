import Target
import Mathlib

open Set

theorem development_continuous {V : Set Space77} {X : Plane77 → Space77}
    {Y : Plane77 → Plane77} (h : development77 V X Y) : ContinuousOn X disk77 := by
  obtain ⟨C, hfinite, hcover, htriangle⟩ := h.2.2.2.2
  let : Finite C := hfinite.to_subtype
  have cover : (⋃ T : C, (T : Set Plane77)) = disk77 := by
    rw [← hcover]
    ext x
    simp
  rw [← cover]
  refine (locallyFinite_of_finite (fun T : C => (T : Set Plane77))).continuousOn_iUnion ?_ ?_
  · intro T
    obtain ⟨a, b, c, ht⟩ := (htriangle T T.property).2.1
    rw [ht]
    exact (by simp : ({a,b,c} : Set Plane77).Finite).isCompact_convexHull ℝ |>.isClosed
  · intro T
    obtain ⟨F, hF⟩ := (htriangle T T.property).2.2.1
    exact F.continuous_of_finiteDimensional.continuousOn.congr hF

theorem edge77_symm {V : Set Space77} {a b : Space77} (h : edge77 V a b) :
    edge77 V b a := by
  obtain ⟨ha, hb, hne, L, k, hk⟩ := h
  exact ⟨hb, ha, hne.symm, L, k, fun x hx => ⟨(hk x hx).1, (hk x hx).2.trans or_comm⟩⟩

theorem edge_hull_vertex {V : Set Space77} {a b x : Space77} (h : edge77 V a b)
    (hx : x ∈ V) (hseg : x ∈ convexHull ℝ {a,b}) : x = a ∨ x = b := by
  obtain ⟨ha, hb, _, L, k, hk⟩ := h
  have hLa := (hk a ha).2.mpr (Or.inl rfl)
  have hLb := (hk b hb).2.mpr (Or.inr rfl)
  rw [convexHull_pair] at hseg
  obtain ⟨u, v, _, _, huv, rfl⟩ := hseg
  apply (hk _ hx).2.mp
  rw [map_add, map_smul, map_smul, hLa, hLb, smul_eq_mul, smul_eq_mul, ← add_mul, huv, one_mul]

theorem edge_hulls_match_off_vertices {V : Set Space77} {a b c d x : Space77}
    (hab : edge77 V a b) (hcd : edge77 V c d)
    (hx : x ∉ V) (hxab : x ∈ convexHull ℝ {a,b}) (hxcd : x ∈ convexHull ℝ {c,d}) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  obtain ⟨ha, hb, hne, L, k, hk⟩ := hab
  have hLa := (hk a ha).2.mpr (Or.inl rfl)
  have hLb := (hk b hb).2.mpr (Or.inr rfl)
  rw [convexHull_pair] at hxab hxcd
  have hLx : L x = k := by
    obtain ⟨u, v, _, _, huv, rfl⟩ := hxab
    rw [map_add, map_smul, map_smul, hLa, hLb, smul_eq_mul, smul_eq_mul, ← add_mul, huv, one_mul]
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hxcd
  have hupos : 0 < u := by
    by_contra! nh
    have hu0 : u = 0 := le_antisymm nh hu
    have hv1 : v = 1 := by linarith
    exact hx (by simpa [hu0,hv1] using hcd.2.1)
  have hvpos : 0 < v := by
    by_contra! nh
    have hv0 : v = 0 := le_antisymm nh hv
    have hu1 : u = 1 := by linarith
    exact hx (by simpa [hu1,hv0] using hcd.1)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hLx
  have hc : L c = k := by
    have hc := (hk c hcd.1).1
    have hd := (hk d hcd.2.1).1
    by_contra h
    have hlt : L c < k := lt_of_le_of_ne hc h
    have h₁ := mul_lt_mul_of_pos_left hlt hupos
    have h₂ := mul_le_mul_of_nonneg_left hd hv
    have hsum : u * k + v * k = k := by rw [← add_mul, huv, one_mul]
    linarith
  have hd : L d = k := by
    apply (mul_right_inj' hvpos.ne').mp
    rw [hc] at hLx
    calc
      v * L d = k - u * k := by linarith
      _ = v * k := by nlinarith [congrArg (fun z : ℝ => z * k) huv]
  rcases (hk c hcd.1).2.mp hc with rfl | rfl <;>
    rcases (hk d hcd.2.1).2.mp hd with rfl | rfl
  · exact (hcd.2.2.1 rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hcd.2.2.1 rfl).elim

theorem closed_edge_hull (a b : Space77) : IsClosed (convexHull ℝ {a,b}) :=
  ((by simp : ({a,b} : Set Space77).Finite).isCompact_convexHull ℝ).isClosed

theorem preconnected_edge_hull {V S : Set Space77} (hfinite : V.Finite)
    (hS : IsPreconnected S) (hne : S.Nonempty) (havoid : Disjoint S V)
    (hcover : ∀ x ∈ S, ∃ a b, edge77 V a b ∧ x ∈ convexHull ℝ {a,b}) :
    ∃ a b, edge77 V a b ∧ S ⊆ convexHull ℝ {a,b} := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, b, hab, hxab⟩ := hcover x hx
  let E := convexHull ℝ {a,b}
  let J := {p : V × V // edge77 V p.1 p.2 ∧
    convexHull ℝ {(p.1 : Space77),(p.2 : Space77)} ≠ E}
  let : Finite V := hfinite.to_subtype
  let G : Set Space77 := ⋃ p : J, convexHull ℝ {(p.1.1 : Space77),(p.1.2 : Space77)}
  have hG : IsClosed G := isClosed_iUnion_of_finite fun _ => closed_edge_hull _ _
  have hdisj : ∀ y ∈ S, y ∈ E → y ∉ G := by
    intro y hy hyE hyG
    obtain ⟨p, hp⟩ := mem_iUnion.mp hyG
    have hyV : y ∉ V := fun h => (Set.disjoint_left.mp havoid hy h)
    have hsides := edge_hulls_match_off_vertices hab p.2.1 hyV hyE hp
    rcases hsides with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · apply p.2.2
      rw [h₁,h₂]
    · apply p.2.2
      rw [h₁,h₂]
      congr 1
      ext z
      simp [or_comm]
  have hcoverEG : S ⊆ E ∪ G := by
    intro y hy
    obtain ⟨c, d, hcd, hycd⟩ := hcover y hy
    by_cases he : convexHull ℝ {c,d} = E
    · exact Or.inl (he ▸ hycd)
    · exact Or.inr (mem_iUnion.mpr
        ⟨⟨(⟨c,hcd.1⟩,⟨d,hcd.2.1⟩),hcd,he⟩, hycd⟩)
  have hSopen : S ⊆ Gᶜ ∪ Eᶜ := by
    intro y hy
    rcases hcoverEG hy with hyE | hyG
    · exact Or.inl (hdisj y hy hyE)
    · exact Or.inr (fun hyE => hdisj y hy hyE hyG)
  have hright : ¬ (S ∩ Eᶜ).Nonempty := by
    rintro ⟨y, hy, hyE⟩
    obtain ⟨z, hz, hzG, hzE⟩ := hS Gᶜ Eᶜ hG.isOpen_compl (closed_edge_hull a b).isOpen_compl
      hSopen ⟨x, hx, hdisj x hx hxab⟩ ⟨y, hy, hyE⟩
    exact (hcoverEG hz).elim hzE hzG
  exact ⟨a,b,hab, fun y hy => by
    by_contra hyE
    exact hright ⟨y,hy,hyE⟩⟩

theorem adjacent_vertices_on_edge {V : Set Space77} (hfinite : V.Finite)
    {f : ℝ → Space77} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hneq : f a ≠ f b)
    (ha : f a ∈ V) (hb : f b ∈ V)
    (havoid : ∀ x ∈ Ioo a b, f x ∉ V)
    (hcover : ∀ t ∈ Ioo a b, ∃ u v, edge77 V u v ∧ f t ∈ convexHull ℝ {u,v}) :
    edge77 V (f a) (f b) := by
  have hc : IsPreconnected (f '' Ioo a b) :=
    isPreconnected_Ioo.image _ (hcont.mono Ioo_subset_Icc_self)
  have hne : (f '' Ioo a b).Nonempty := (nonempty_Ioo.mpr hab).image f
  have hd : Disjoint (f '' Ioo a b) V := Set.disjoint_left.2 (by
    rintro x ⟨t, ht, rfl⟩
    exact havoid t ht)
  obtain ⟨u,v,huv,hH⟩ := preconnected_edge_hull hfinite hc hne hd (by
    rintro x ⟨t, ht, rfl⟩
    exact hcover t ht)
  have hmaps : MapsTo f (Ioo a b) (convexHull ℝ {u,v}) := fun t ht => hH (mem_image_of_mem f ht)
  have hclosed : MapsTo f (Icc a b) (convexHull ℝ {u,v}) := by
    have hcl := hmaps.closure_of_continuousOn (by rwa [closure_Ioo hab.ne])
    rwa [closure_Ioo hab.ne, (closed_edge_hull u v).closure_eq] at hcl
  rcases edge_hull_vertex huv ha (hclosed ⟨le_rfl, hab.le⟩) with hau | hav <;>
    rcases edge_hull_vertex huv hb (hclosed ⟨hab.le, le_rfl⟩) with hbu | hbv
  · exact (hneq (hau.trans hbu.symm)).elim
  · simpa only [hau,hbv] using huv
  · simpa only [hav,hbu] using edge77_symm huv
  · exact (hneq (hav.trans hbv.symm)).elim

theorem disk77_preimage :
    disk77 = (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) ⁻¹'
      (univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) 1)) := by
  ext p
  simp only [disk77, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_Icc]
  rfl

theorem disk77_closed : IsClosed disk77 := by
  rw [disk77_preimage]
  exact (isClosed_set_pi fun _ _ => isClosed_Icc).preimage (PiLp.homeomorph 2 _).continuous

theorem disk77_interior {p : Plane77} :
    p ∈ interior disk77 ↔ ∀ i, 0 < p i ∧ p i < 1 := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  have he := e.isOpenMap.preimage_interior_eq_interior_preimage
    e.continuous (univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) 1))
  rw [disk77_preimage, ← he, interior_pi_set (Set.toFinite _)]
  simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, interior_Icc, mem_Ioo]
  rfl

noncomputable def zipperParam (t : ℝ) : Plane77 := !₂[min t 1, max (t - 1) 0]

theorem zipperParam_continuous : Continuous zipperParam := by
  apply (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id.min continuous_const
  · exact (continuous_id.sub continuous_const).max continuous_const

theorem zipperParam_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    zipperParam t ∈ frontier disk77 := by
  have hmem : zipperParam t ∈ disk77 := by
    intro i
    fin_cases i
    · change 0 ≤ min t 1 ∧ min t 1 ≤ 1
      exact ⟨le_min ht.1 zero_le_one, min_le_right _ _⟩
    · change 0 ≤ max (t-1) 0 ∧ max (t-1) 0 ≤ 1
      exact ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩
  rw [mem_frontier_iff_notMem_interior hmem, disk77_interior]
  intro h
  by_cases ht' : t ≤ 1
  · have hx := (h (1 : Fin 2)).1
    change 0 < max (t-1) 0 at hx
    rw [max_eq_right (by linarith)] at hx
    exact (lt_irrefl _ hx)
  · have hx := (h (0 : Fin 2)).2
    change min t 1 < 1 at hx
    rw [min_eq_right (by linarith)] at hx
    exact (lt_irrefl _ hx)

theorem zipperParam_order {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    zipperParam t 1 ≤ zipperParam t 0 := by
  change max (t-1) 0 ≤ min t 1
  have h₁ := ht.1
  have h₂ := ht.2
  exact max_le (le_min (by linarith) (by linarith)) (le_min h₁ zero_le_one)

theorem zipperParam_sum (t : ℝ) : zipperParam t 0 + zipperParam t 1 = t := by
  change min t 1 + max (t-1) 0 = t
  by_cases h : t ≤ 1
  · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    linarith

theorem frontier_disk77_coords {p : Plane77} (hp : p ∈ frontier disk77) :
    p ∈ disk77 ∧ (p 1 = 0 ∨ p 0 = 1 ∨ p 0 = 0 ∨ p 1 = 1) := by
  have hmem : p ∈ disk77 := disk77_closed.closure_eq ▸ frontier_subset_closure hp
  refine ⟨hmem, ?_⟩
  by_contra! h
  apply (mem_frontier_iff_notMem_interior hmem).mp hp
  rw [disk77_interior]
  intro i
  fin_cases i
  · exact ⟨lt_of_le_of_ne (hmem 0).1 (Ne.symm h.2.2.1), lt_of_le_of_ne (hmem 0).2 h.2.1⟩
  · exact ⟨lt_of_le_of_ne (hmem 1).1 (Ne.symm h.1), lt_of_le_of_ne (hmem 1).2 h.2.2.2⟩

theorem zipperParam_rep {p : Plane77} (hp : p ∈ frontier disk77) :
    ∃ t ∈ Icc (0 : ℝ) 2, zipperParam t = p ∨ zipperParam t = flip77 p := by
  obtain ⟨hmem, hs⟩ := frontier_disk77_coords hp
  obtain ⟨h₀, h₀'⟩ := hmem 0
  obtain ⟨h₁, h₁'⟩ := hmem 1
  refine ⟨p 0 + p 1, ⟨by linarith, by linarith⟩, ?_⟩
  rcases hs with h | h | h | h
  · left
    apply PiLp.ext
    intro i
    fin_cases i
    · change min (p 0 + p 1) 1 = p 0
      rw [h, add_zero, min_eq_left h₀']
    · change max (p 0 + p 1 - 1) 0 = p 1
      rw [h, add_zero, max_eq_right (by linarith)]
  · left
    apply PiLp.ext
    intro i
    fin_cases i
    · change min (p 0 + p 1) 1 = p 0
      rw [h, min_eq_right (by linarith)]
    · change max (p 0 + p 1 - 1) 0 = p 1
      rw [h, max_eq_left (by linarith)]
      ring
  · right
    apply PiLp.ext
    intro i
    fin_cases i
    · change min (p 0 + p 1) 1 = p 1
      rw [h, zero_add, min_eq_left h₁']
    · change max (p 0 + p 1 - 1) 0 = p 0
      rw [h, zero_add, max_eq_right (by linarith)]
  · right
    apply PiLp.ext
    intro i
    fin_cases i
    · change min (p 0 + p 1) 1 = p 1
      rw [h, min_eq_right (by linarith)]
    · change max (p 0 + p 1 - 1) 0 = p 0
      rw [h, add_sub_cancel_right, max_eq_left h₀]

theorem zipper_inc {V : Set Space77} {X : Plane77 → Space77} {Y : Plane77 → Plane77}
    (h : development77 V X Y) :
    InjOn (X ∘ zipperParam) (Icc (0 : ℝ) 2) := by
  intro a ha b hb he
  have ha' : zipperParam a ∈ disk77 := disk77_closed.closure_eq ▸
    frontier_subset_closure (zipperParam_mem ha)
  have hb' : zipperParam b ∈ disk77 := disk77_closed.closure_eq ▸
    frontier_subset_closure (zipperParam_mem hb)
  rcases (h.2.2.1 _ ha' _ hb').mp he with hh | ⟨_,hh⟩
  · have := congrArg (fun p : Plane77 => p 0 + p 1) hh
    simpa only [zipperParam_sum] using this
  · have he₀ := congrArg (fun p : Plane77 => p 0) hh
    have he₁ := congrArg (fun p : Plane77 => p 1) hh
    change zipperParam b 0 = zipperParam a 1 at he₀
    change zipperParam b 1 = zipperParam a 0 at he₁
    rw [← zipperParam_sum a, ← zipperParam_sum b, he₀, he₁, add_comm]

theorem zipper_vertices_hit {V : Set Space77} {X : Plane77 → Space77}
    {Y : Plane77 → Plane77} (h : development77 V X Y) :
    V ⊆ (X ∘ zipperParam) '' (Icc (0 : ℝ) 2) := by
  intro v hv
  obtain ⟨p,hp,rfl⟩ := h.2.1 hv
  obtain ⟨t,ht,he⟩ := zipperParam_rep hp
  refine ⟨t,ht,?_⟩
  have hp' := (frontier_disk77_coords hp).1
  have ht' := (frontier_disk77_coords (zipperParam_mem ht)).1
  exact ((h.2.2.1 _ hp' _ ht').mpr
    (he.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨hp,h⟩))).symm

theorem path_of_edge_parameter {V : Set Space77} {f : ℝ → Space77} (hV : V.Finite)
    (hinj : InjOn f (Icc (0 : ℝ) 2)) (hcont : ContinuousOn f (Icc (0 : ℝ) 2))
    (hhit : V ⊆ f '' Icc (0 : ℝ) 2)
    (hcover : ∀ t ∈ Icc (0 : ℝ) 2, ∃ u v, edge77 V u v ∧ f t ∈ convexHull ℝ {u,v}) :
    path77 V := by
  classical
  let D := Icc (0 : ℝ) 2 ∩ f ⁻¹' V
  have hD : D.Finite := (hV.subset (by rintro _ ⟨t,ht,rfl⟩; exact ht.2)).of_finite_image
    (hinj.mono inter_subset_left)
  let l := hD.toFinset.sort (· ≤ ·)
  have hmem : ∀ t, t ∈ l ↔ t ∈ D := fun _ => (Finset.mem_sort _).trans hD.mem_toFinset
  have hsort : l.SortedLT := hD.toFinset.sortedLT_sort
  have hn : l.Nodup := hD.toFinset.sort_nodup _
  refine ⟨l.map f, hn.map_on (fun x hx y hy => hinj ((hmem x).mp hx).1 ((hmem y).mp hy).1),
    ?_, ?_⟩
  · intro v
    constructor
    · simp only [List.mem_map]
      rintro ⟨t, ht, rfl⟩
      exact ((hmem t).mp ht).2
    · intro hv
      obtain ⟨t,ht,rfl⟩ := hhit hv
      exact List.mem_map.mpr ⟨t, (hmem t).mpr ⟨ht,hv⟩, rfl⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < l.length := by simpa using hi
    have hi₀ : i < l.length := by omega
    let a := l[i]
    let b := l[i+1]
    have ha : a ∈ D := (hmem a).mp (List.getElem_mem hi₀)
    have hb : b ∈ D := (hmem b).mp (List.getElem_mem hi')
    have hab : a < b := hsort.getElem_lt_getElem_of_lt (Nat.lt_succ_self i)
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 2 := Icc_subset_Icc ha.1.1 hb.1.2
    have hne : f a ≠ f b := fun he => hab.ne (hinj ha.1 hb.1 he)
    have havoid : ∀ t ∈ Ioo a b, f t ∉ V := by
      intro t ht hfv
      have ht' : t ∈ D := ⟨hsub (Ioo_subset_Icc_self ht), hfv⟩
      obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp ((hmem t).mpr ht')
      have haj : a < l[j] := by rw [hjt]; exact ht.1
      have hjb : l[j] < b := by rw [hjt]; exact ht.2
      have hleft : i < j := hsort.getElem_lt_getElem_iff.mp haj
      have hright : j < i+1 := hsort.getElem_lt_getElem_iff.mp hjb
      omega
    simp only [List.getElem_map]
    exact adjacent_vertices_on_edge hV hab (hcont.mono hsub) hne ha.2 hb.2 havoid
      (fun t ht => hcover t (hsub (Ioo_subset_Icc_self ht)))

theorem wishpool_solution : wishpool_target_prop := by
  intro V hV hpath
  rintro ⟨X,Y,hdev,hedges⟩
  apply hpath
  refine path_of_edge_parameter hV.1 (zipper_inc hdev) ?_ (zipper_vertices_hit hdev) ?_
  · exact (development_continuous hdev).comp zipperParam_continuous.continuousOn
      (fun _ ht => (frontier_disk77_coords (zipperParam_mem ht)).1)
  · intro _ ht
    exact hedges _ (zipperParam_mem ht)
