import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0027
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0027
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,6905,16,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4263982907036473,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]),((513,6906,3,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3925678988211865,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]),((513,6906,4,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3214281744161136,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]),((513,6906,5,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3925678267635924,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]),((513,6907,2,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3530719786074936,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]),((513,6907,3,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4150625502975707,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]),((513,6907,10,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3519236687889051,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2459019439739819),(-679924198342820,0),(-1076360310941549,0)]),((513,6907,11,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4115113358905994,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]),((513,6915,2,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(-4305063661973436,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2366034158665455),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((513,6915,3,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2235325285960356),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((513,6916,2,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-679924198342820,0),(-4271501396398390,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2410616192096721),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((513,6916,3,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2284225010426375),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((513,6922,1,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-8159090380113836,-5439393586742557),(-4268108204295144,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2241295978202339),(-1359848396685640,-1019886297514230),(-2152720621883098,-1076360310941549)]),((513,6923,8,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4258085713540409,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((513,6944,1,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6201226102588252,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]),((513,6944,2,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6373228300132726,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L6905S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6905S16O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6905S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L6906S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6906S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6906S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L6906S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6906S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6906S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L6906S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6906S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6906S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L6907S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6907S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6907S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L6907S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6907S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6907S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L6907S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6907S10O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6907S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L6907S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6907S11O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6907S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L6915S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6915S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6915S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L6915S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6915S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6915S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L6916S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6916S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6916S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L6916S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6916S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6916S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L6922S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6922S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6922S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L6923S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6923S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6923S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L6944S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6944S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6944S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L6944S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L6944S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L6944S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0027
