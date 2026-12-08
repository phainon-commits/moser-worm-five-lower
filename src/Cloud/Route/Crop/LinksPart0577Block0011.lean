import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0011
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,839,6,0),[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3309242844464019),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((577,839,8,0),[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-5439393586742557,-4079545190056918),(-4305441243766195,-3392728052340422),(-1359848396685640,0),(-1076360310941549,0)]),((577,839,10,0),[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3309242844464019),(-1359848396685640,0),(-1076360310941549,0)]),((577,841,0,0),[(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(849905247928524,1019886297514229),(-2959990855089260,-2825445816221567),(-4079545190056918,-2719696793371279),(-4305441243766195,-3454088696543419),(-1359848396685640,0),(-1076360310941549,0)]),((577,841,1,0),[(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(849905247928524,1019886297514229),(-2959990855089260,-2825445816221567),(-4079545190056918,-2719696793371279),(-4305441243766195,-3279271929375823),(-1359848396685640,0),(-1076360310941549,0)]),((577,841,2,0),[(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(679924198342819,849905247928524),(-2959990855089260,-2825445816221567),(-4079545190056918,-2719696793371279),(-4305441243766195,-3421088480201869),(-1359848396685640,0),(-1076360310941549,0)]),((577,841,3,0),[(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(679924198342819,849905247928524),(-2959990855089260,-2825445816221567),(-4079545190056918,-2719696793371279),(-4305441243766195,-3244756341831656),(-1359848396685640,0),(-1076360310941549,0)]),((577,841,4,0),[(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(849905247928524,1019886297514229),(-2959990855089260,-2825445816221567),(-4079545190056918,-2719696793371279),(-4305441243766195,-3737950220768611),(-1359848396685640,0),(-1076360310941549,0)]),((577,841,5,0),[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(849905247928524,1019886297514229),(-2959990855089260,-2825445816221567),(-4079545190056918,-2719696793371279),(-4305441243766195,-3564197023689015),(-1359848396685640,0),(-1076360310941549,0)]),((577,841,6,0),[(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(679924198342819,849905247928524),(-2959990855089260,-2825445816221567),(-4079545190056918,-2719696793371279),(-4305441243766195,-3704881549712726),(-1359848396685640,0),(-1076360310941549,0)]),((577,841,7,0),[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(679924198342819,849905247928524),(-2959990855089260,-2825445816221567),(-4079545190056918,-2719696793371279),(-4305441243766195,-3529612260854572),(-1359848396685640,0),(-1076360310941549,0)]),((577,843,0,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-2719696793371279,-2379734694199870),(-4305441243766195,-2854184006019756),(-1359848396685640,0),(-1076360310941549,0)]),((577,844,0,0),[(61899580330248853,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(1019886297514229,1189867347099934),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3391732936966758),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((577,844,1,0),[(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(0,3537118876014220),(1019886297514229,1189867347099934),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3217929299571335),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((577,844,2,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2728469445157425),(-1359848396685640,0),(-2152720621883098,0)]),((577,844,3,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2728469445157425),(-2719696793371279,-1359848396685640),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L839S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L839S6O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L839S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L839S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L839S8O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L839S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L839S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L839S10O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L839S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L841S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L841S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L841S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L841S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L841S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L841S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L841S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L841S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L841S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L841S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L841S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L841S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L841S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L841S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L841S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L841S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L841S5O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L841S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L841S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L841S6O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L841S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L841S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L841S7O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L841S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L843S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L843S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L843S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L844S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L844S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L844S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L844S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L844S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L844S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0011
