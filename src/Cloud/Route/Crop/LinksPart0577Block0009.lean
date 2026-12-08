import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0009
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,584,3,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2856063268072265),(-1359848396685640,0),(-2152720621883098,0)]),((577,584,4,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2817067139330819),(-1359848396685640,0),(-2152720621883098,0)]),((577,585,3,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2817067859906760),(-1359848396685640,0),(-2152720621883098,0)]),((577,585,4,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-4305441243766195,-2775851636693005),(-1359848396685640,0),(-2152720621883098,0)]),((577,586,0,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,4419507289228326),(-3229080932824647,-2959990855089260),(-1359848396685640,0),(-6428528900677134,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]),((577,586,2,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2638967428178855),(-1359848396685640,0),(-2152720621883098,0)]),((577,586,3,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-4305441243766195,-2575096297399576),(-1359848396685640,0),(-2152720621883098,0)]),((577,598,0,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(6119317785085375,6289298834671080),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-4305441243766195,-3388495389266634),(-1359848396685640,0),(-1076360310941549,0)]),((577,598,1,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(6119317785085375,6289298834671080),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-4305441243766195,-3345229848078441),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((577,598,2,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-4305441243766195,-2847363034168126),(-1359848396685640,0),(-2152720621883098,0)]),((577,641,3,0),[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-8441552185574841,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-5025603573555695),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((577,757,0,0),[(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-6458161865649292,-4986786868223404),(-339962099171410,0),(-2152720621883098,-1076360310941549)]),((577,761,0,0),[(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6458161865649292,-4518005381570558),(-2719696793371279,0),(-2152720621883098,0)]),((577,763,1,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4234907667842169,-3767261088295421),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((577,763,3,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4183059346628118,-3767261088295421),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((577,806,1,0),[(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-6145847679842283,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L584S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L584S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L584S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L584S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L584S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L584S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L585S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L585S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L585S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L585S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L585S4O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L585S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L586S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L586S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L586S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L586S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L586S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L586S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L586S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L586S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L586S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L598S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L598S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L598S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L598S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L598S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L598S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L598S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L598S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L598S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L641S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L641S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L641S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L757S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L757S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L757S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L761S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L761S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L761S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L763S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L763S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L763S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L763S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L763S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L763S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L806S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L806S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L806S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0009
