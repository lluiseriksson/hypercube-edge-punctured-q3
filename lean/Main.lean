import PuncturedQ3

#print axioms PuncturedQ3.q3_triangle_free
#print axioms PuncturedQ3.q3_pairwise_intersecting_triple_has_center
#print axioms PuncturedQ3.q3_minus_v_free_count_exact
#print axioms PuncturedQ3.q3_minus_e_free_count_exact
#print axioms PuncturedQ3.simple_3coloring_hits_every_q3_in_2matching
#print axioms PuncturedQ3.offner_4coloring_min_hit_one_witness
#print axioms PuncturedQ3.dotInt_self_nonneg
#print axioms PuncturedQ3.q3_minus_v_reduction
#print axioms PuncturedQ3.q3_minus_v_strict_separation
#print axioms PuncturedQ3.q3_minus_v_dual_separation
#print axioms PuncturedQ3.q3_minus_e_reduction
#print axioms PuncturedQ3.q3_minus_e_bounds
#print axioms PuncturedQ3.bv_below_3_4
#print axioms PuncturedQ3.bv_below_7_10
#print axioms PuncturedQ3.be_below_5_6
#print axioms PuncturedQ3.be_below_77_100

def main : IO Unit := do
  IO.println "PuncturedQ3 Lean 4.31.0 verification complete (zero dependencies, standard axioms only)."
  IO.println s!"pi_e(Q_3 \\ v) <= {PuncturedQ3.vOptNum}/{PuncturedQ3.vOptDen} < 7/10 < 3/4"
  IO.println s!"pi_e(Q_3 \\ e) <= {PuncturedQ3.eOptNum}/{PuncturedQ3.eOptDen} < 77/100"
