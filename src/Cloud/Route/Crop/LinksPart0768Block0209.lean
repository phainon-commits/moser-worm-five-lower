import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0209
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0209
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,29910,17,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-769460532750550)]),((768,29914,1,0),[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1146805256024907)]),((768,29916,2,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1110382303966556)]),((768,29916,8,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3218631861113206,-2152720621883098)]),((768,29919,0,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8072702332061615,-7938157293193922),(-14278408165199213,-13598483966856393),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1100073744563490)]),((768,29932,8,0),[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1077782007271916)]),((768,29939,0,0),[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-13598483966856393,-12918559768513574),(-8610882487532389,-8341792409797002),(-12238635570170754,-11898673470999344),(-10225422953944712,-9687242798473938),(-4759469388399738,-4079545190056918),(-2152720621883098,-1440961648710298)]),((768,29939,1,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-11898673470999344),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1087043569833611)]),((768,29940,2,0),[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-13598483966856393,-12918559768513574),(-8610882487532389,-8341792409797002),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1189944696423534)]),((768,29942,6,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1381063773666270)]),((768,29945,1,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-1010336819828356)]),((768,29953,1,0),[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1180624046634728)]),((768,29953,10,0),[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1133093416455430)]),((768,29953,11,0),[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1181183213564462)]),((768,29960,10,0),[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1357683246128784)]),((768,29965,1,0),[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-8610882487532389,-8341792409797002),(-13598483966856393,-12918559768513574),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1192643253320254)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L29910S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29910S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29910S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L29914S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29914S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29914S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L29916S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29916S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29916S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L29916S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29916S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29916S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L29919S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29919S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29919S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L29932S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29932S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29932S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L29939S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29939S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29939S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L29939S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29939S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29939S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L29940S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29940S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29940S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L29942S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29942S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29942S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L29945S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29945S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29945S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L29953S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29953S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29953S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L29953S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29953S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29953S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L29953S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29953S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29953S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L29960S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29960S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29960S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L29965S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L29965S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L29965S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0209
