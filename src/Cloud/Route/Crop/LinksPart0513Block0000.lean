import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0000
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,635,0,0),[(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8168804104078118,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-5816222377643602),(-5779355685913967,-5439393586742557),(-2152720621883098,0)]),((513,760,0,0),[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,-3229080932824647),(-12238635570170754,-10878787173485114),(-5974778628140600,-4305441243766195),(-5779355685913967,-5439393586742557),(-1076360310941549,0)]),((513,760,2,0),[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-3750414743385293,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-3074477761936569),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]),((513,781,3,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-3937719812175602,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((513,789,1,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-3993096793769690,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]),((513,789,2,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-3611924371100038,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]),((513,806,0,0),[(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-3926419019702634,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2182331249001102),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]),((513,806,1,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4151505326198910,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-1314373749808228),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]),((513,809,0,0),[(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-3459113993151625,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]),((513,809,1,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-3404716994836453,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1537616102473073),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]),((513,814,2,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-3519840530527089,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-2170565685046589),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((513,814,3,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-854610991625169),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((513,923,2,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-2152720621883098,-1076360310941549),(-16318180760227671,-13598483966856393),(-2152720621883098,-417542052108415),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((513,972,0,0),[(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-1596157133021367,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-1255352095107701),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((513,972,2,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8132458974221328,-4305441243766195),(-8159090380113836,-5439393586742557),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L635S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L635S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L635S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L760S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L760S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L760S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L760S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L760S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L760S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L781S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L781S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L781S0O0.localLedger at h
  simp at h
theorem linksP513L781S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L781S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L781S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L789S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L789S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L789S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L789S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L789S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L789S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L806S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L806S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L806S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L806S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L806S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L806S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L809S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L809S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L809S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L809S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L809S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L809S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L814S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L814S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L814S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L814S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L814S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L814S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L923S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L923S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L923S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L972S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L972S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L972S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L972S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L972S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L972S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0000
