import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0010
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,4211,0,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-3403193697298491,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4211,1,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-3890664041541014,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4211,3,0),[(56593902016227524,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-76361594129813),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4212,3,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-284256399840520),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4212,6,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-145028878368256),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4212,14,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-317400731370145),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4213,0,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-3988898718341041,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4213,1,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-3988900880068862,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4213,9,0),[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-3846788172531320,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4213,10,0),[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4049817649492586,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4214,3,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-100835235368855),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4214,7,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-707591882509585),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4214,16,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-213595281975047),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,4259,2,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-769072862894625),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((513,4320,1,0),[(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2152720621883098,-2018175583015405),(-7479166181771017,-6799241983428197),(-3229080932824647,-2241407667473098),(-3059658892542689,-2719696793371279),(-538180155470775,0)]),((513,4350,3,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-3535839478131330,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3260442559477773),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L4211S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4211S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4211S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L4211S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4211S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4211S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L4211S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4211S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4211S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L4212S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4212S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4212S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L4212S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4212S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4212S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L4212S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4212S14O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4212S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L4213S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4213S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4213S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L4213S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4213S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4213S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L4213S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4213S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4213S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L4213S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4213S10O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4213S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L4214S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4214S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4214S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L4214S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4214S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4214S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L4214S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4214S16O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4214S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L4259S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4259S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4259S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L4320S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4320S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4320S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L4350S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L4350S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L4350S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0010
