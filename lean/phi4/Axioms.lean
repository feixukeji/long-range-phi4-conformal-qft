import ConformalPhi4
import Lean.Util.CollectAxioms

/- Check all project declarations, including private and generated ones. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut declarations := 0
  let mut theorems := 0
  let mut violations := 0
  let mut bmsModules := 0
  let mut bmsDeclarations := 0
  let mut bmsTheorems := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`ConformalPhi4).isPrefixOf mod do continue
    modules := modules + 1
    let bms := (`ConformalPhi4.BMS).isPrefixOf mod
    if bms then bmsModules := bmsModules + 1
    for decl in env.header.moduleData[i]!.constNames do
      declarations := declarations + 1
      if bms then bmsDeclarations := bmsDeclarations + 1
      if let some (.thmInfo _) := env.find? decl then
        theorems := theorems + 1
        if bms then bmsTheorems := bmsTheorems + 1
      for ax in ← collectAxioms decl do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          violations := violations + 1
          logError m!"{mod}: {decl} depends on {ax}"
  if bmsTheorems == 0 then throwError "Empty BMS audit"
  IO.println s!"Modules {modules}, declarations {declarations}, theorems {theorems}, violations {violations}"
  IO.println s!"BMS/ modules {bmsModules}, declarations {bmsDeclarations}, theorems {bmsTheorems}"

example : ConformalPhi4.BMS.BMSEstimatesOrder 9 := ConformalPhi4.BMS.bmsEstimatesOrder9
example : ConformalPhi4.BMS.BMSEstimatesOrder 10 := ConformalPhi4.BMS.bmsEstimatesOrder10
example : ConformalPhi4.MainStatement := ConformalPhi4.main
#check ConformalPhi4.BMS.bmsEstimatesOrder9
#check ConformalPhi4.BMS.bmsEstimatesOrder10
#check ConformalPhi4.BMS.bmsEstimates
#check ConformalPhi4.Flow.FC.theoremDWardFamily
#check ConformalPhi4.Flow.FC.theoremDPointFamily
#check ConformalPhi4.Flow.FC.theoremFDataFamily
#check ConformalPhi4.Flow.FC.theoremFLimitFamily
#check ConformalPhi4.Flow.FC.theoremUVFamily
#check ConformalPhi4.main
#print axioms ConformalPhi4.BMS.bmsEstimatesOrder9
#print axioms ConformalPhi4.BMS.bmsEstimatesOrder10
#print axioms ConformalPhi4.mainWithBounds
#print axioms ConformalPhi4.main

open ConformalPhi4

#print axioms BMS.bmsEstimatesOrder
#print axioms BMS.bmsEstimates
#print axioms BMS.Order.local_uniform
#print axioms BMS.Order.fluctuation_uniform
#print axioms BMS.Order.extraction_uniform
#print axioms BMS.Order.stability_uniform
#print axioms BMS.Order.coefficients_uniform
#print axioms BMS.Order.quartic_readout
#print axioms BMS.Order.linear_uniform
#print axioms BMS.Order.Interpolation.quadratic_vanish
#print axioms BMS.Order.Interpolation.cubic_vanish
#print axioms BMS.Order.Interpolation.contours_uniform
#print axioms BMS.Order.Interpolation.path_jets_uniform
#print axioms BMS.Order.remainder_uniform
#print axioms BMS.Order.step_regular
#print axioms BMS.Order.step_analytic
#print axioms Flow.FC.UV.Common.normalizedPoints
#print axioms Flow.FC.UV.pairedFamily
#print axioms Flow.FC.laplaceEstimates
#print axioms Flow.FC.uvEstimates
#print axioms BMS.bmsEstimatesOrder_nine_iff
#print axioms Flow.FC.theoremDWardFamily
#print axioms Flow.FC.theoremDPointFamily
#print axioms Limit.WardCase.schwartz
#print axioms Flow.FC.pointCases
#print axioms Flow.FC.theoremUVFamily
#print axioms Flow.FC.main_of_parts
#print axioms mobius_covariance
#print axioms Flow.Bulk.lemma_15_6
#print axioms Flow.Bulk.prop_15_5
#print axioms Flow.Bulk.lemma_15_7
#print axioms Flow.Dat.lemma_14_2_b
#print axioms Flow.Bulk.lemma_15_7_lim
#print axioms Cov141.lemma_14_1_a
#print axioms Cov141.lemma_14_1_b
#print axioms Cov141.lemma_14_1_b_pos
#print axioms Cov141.lemma_14_1_c0
#print axioms Cov141.lemma_14_1_c2
#print axioms Cov141.lemma_14_1_d0
#print axioms Cov141.lemma_14_1_d2
#print axioms BMS.lemma_14_3
#print axioms Ward1.ward_cut
#print axioms Ward1.DD_conf
#print axioms ConformalPhi4.Flow.Bulk.lemma_9_7_b
#print axioms ConformalPhi4.Flow.FC.lemma_9_7_b_sm
#print axioms ConformalPhi4.Flow.FC.theoremFDataFamily
#print axioms ConformalPhi4.Flow.FC.theoremFLimitFamily
