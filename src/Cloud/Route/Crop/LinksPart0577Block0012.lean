import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0012
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,844,4,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2728469445157425),(-1359848396685640,0),(-2152720621883098,0)]),((577,844,5,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2199356296744444),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((577,844,6,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2199356296744444),(-1359848396685640,0),(-2152720621883098,0)]),((577,844,7,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2199356296744444),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((577,844,8,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2199356296744444),(-1359848396685640,0),(-2152720621883098,0)]),((577,844,9,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2645494405046811),(-2719696793371279,0),(-2152720621883098,0)]),((577,844,10,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-4305441243766195,-2562520085512137),(-2719696793371279,0),(-2152720621883098,0)]),((577,844,11,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2645494405046811),(-2719696793371279,0),(-2152720621883098,0)]),((577,844,12,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-4305441243766195,-2562520085512137),(-2719696793371279,0),(-2152720621883098,0)]),((577,844,13,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2432263734497596),(-2719696793371279,0),(-2152720621883098,0)]),((577,844,14,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2432263734497596),(-2719696793371279,0),(-2152720621883098,0)]),((577,854,0,0),[(62783860049252408,63078619955586927),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2825445816221567),(-4079545190056918,-2719696793371279),(-4305441243766195,-3802293328788839),(-1359848396685640,0),(-1076360310941549,0)]),((577,854,1,0),[(62489100142917890,62783860049252408),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2825445816221567),(-4079545190056918,-2719696793371279),(-4305441243766195,-3715352959278317),(-1359848396685640,0),(-1076360310941549,0)]),((577,855,0,0),[(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-3094535893956954),(-4079545190056918,-2719696793371279),(-4305441243766195,-3533719543714733),(-1359848396685640,0),(-1076360310941549,0)]),((577,855,1,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2447255316937187),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((577,855,2,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2352501021929192),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L844S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L844S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S5O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L844S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S6O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L844S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S7O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L844S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S8O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L844S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S9O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L844S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S10O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L844S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S11O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L844S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S12O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L844S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S13O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L844S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S14O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L854S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L854S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L854S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L854S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L854S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L854S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L855S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L855S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L855S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L855S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L855S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L855S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L855S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L855S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L855S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0012
