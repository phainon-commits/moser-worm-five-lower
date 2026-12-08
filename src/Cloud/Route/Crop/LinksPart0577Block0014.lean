import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0014
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,858,4,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2273311887809331),(-2719696793371279,0),(-2152720621883098,0)]),((577,858,5,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2685659307963552),(-2719696793371279,0),(-2152720621883098,0)]),((577,858,6,0),[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2685659307963552),(-2719696793371279,0),(-2152720621883098,0)]),((577,858,7,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2233034575045890),(-2719696793371279,0),(-2152720621883098,0)]),((577,858,8,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2233034575045890),(-2719696793371279,0),(-2152720621883098,0)]),((577,859,0,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,1699810495857048),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-2978275109288412),(-1359848396685640,0),(-2152720621883098,0)]),((577,859,1,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,1699810495857048),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-2978275109288412),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((577,859,2,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2244635127110056),(-2719696793371279,0),(-2152720621883098,0)]),((577,861,0,0),[(63668139768255964,64257659580925000),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3111972930994205),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((577,861,1,0),[(63668139768255964,64257659580925000),(336026293221350912,339563412097365133),(0,3537118876014220),(0,339962099171409),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3047056244525435),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((577,861,2,0),[(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2478131275406498),(-1359848396685640,0),(-2152720621883098,0)]),((577,861,3,0),[(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2478131275406498),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((577,861,4,0),[(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2478131275406498),(-1359848396685640,0),(-2152720621883098,0)]),((577,861,5,0),[(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2967880801348441),(-2719696793371279,0),(-2152720621883098,0)]),((577,861,6,0),[(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2967880801348441),(-2719696793371279,0),(-2152720621883098,0)]),((577,861,7,0),[(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2377499963028771),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L858S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L858S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L858S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L858S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L858S5O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L858S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L858S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L858S6O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L858S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L858S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L858S7O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L858S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L858S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L858S8O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L858S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L859S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L859S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L859S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L859S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L859S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L859S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L859S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L859S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L859S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L861S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L861S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L861S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L861S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L861S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L861S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L861S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L861S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L861S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L861S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L861S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L861S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L861S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L861S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L861S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L861S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L861S5O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L861S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L861S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L861S6O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L861S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L861S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L861S7O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L861S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0014
