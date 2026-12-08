import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0039
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0039
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,8080,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-340463484917924),(-2719696793371279,0),(-2152720621883098,0)]),((513,8080,1,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-524737090727058),(-2719696793371279,0),(-2152720621883098,0)]),((513,8080,5,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-2719696793371279,0),(-1076360310941549,0),(-5439393586742557,0),(-4305441243766195,-989790317464381),(-2719696793371279,0),(-2152720621883098,0)]),((513,8082,0,0),[(58951981266903670,61310060517579817),(321877817717294032,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-126213199413073),(-2719696793371279,-1359848396685640),(-538180155470775,0)]),((513,8083,0,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-5439393586742557,-4079545190056918),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-2152720621883098,-360570435958268),(-2719696793371279,0),(-2152720621883098,0)]),((513,8179,9,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4314654527739883),(-2719696793371279,0),(-2152720621883098,0)]),((513,8206,0,0),[(61310060517579817,66026219018932111),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5380576575609098,-4305441243766195),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1210905349809243,-1076360310941549)]),((513,8216,0,0),[(63668139768255964,66026219018932111),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-6799241983428197,-5439393586742557),(-6458161865649292,-4682922876469223),(-679924198342820,0),(-2152720621883098,-1076360310941549)]),((513,8485,9,0),[(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3295005705034005),(-1359848396685640,0),(-1076360310941549,0)]),((513,8508,2,0),[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-2966209065166762,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,8508,5,0),[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-2918379395972207,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]),((513,8516,1,0),[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2388316528469804),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,8516,2,0),[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2436680865012121),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,8528,0,0),[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-3094535893956954),(-4759469388399738,-4079545190056918),(-4305441243766195,-3387321571059756),(-1359848396685640,-1019886297514230),(-538180155470775,0)]),((513,8529,2,0),[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-3229080932824647,-2292533251018948),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8531,0,0),[(63668139768255964,64847179393594037),(333373454064340247,334257733783343802),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2236884612295337),(-2719696793371279,-1359848396685640),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L8080S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8080S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8080S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L8080S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8080S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8080S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L8080S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8080S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8080S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L8082S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8082S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8082S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L8083S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8083S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8083S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L8179S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8179S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8179S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L8206S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8206S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8206S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L8216S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8216S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8216S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L8485S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8485S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8485S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L8508S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8508S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8508S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L8508S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8508S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8508S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L8516S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8516S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8516S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L8516S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8516S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8516S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L8528S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8528S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8528S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L8529S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8529S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8529S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L8531S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8531S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8531S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0039
