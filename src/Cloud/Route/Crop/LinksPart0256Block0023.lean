import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0023
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0023
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,9012,0,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-15550954733468236,-13598483966856393),(-10225422953944712,-9687242798473938),(-10878787173485114,-8926400353970323),(-13987139930954853,-12916323731298583),(-2719696793371279,-538708337635072),(-3348916314589422,-2152720621883098)]),((256,9012,1,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-14544765548752703,-12916323731298583),(-2719696793371279,0),(-3907279081574280,-2152720621883098)]),((256,9012,2,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-16770181474380964,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,9012,3,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030335507034689),(-10878787173485114,-7256463450413521),(-14959451237833455,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,9012,4,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10316296226937823,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10311524573060631),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,9012,5,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-9473770734984694),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,9050,1,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-17678029156913310,-16318180760227671),(-15069044353181680,-13153363672069809),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,9061,0,0),[(63668139768255964,66026219018932111),(152096111668611465,155633230544625685),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16838561248819196,-15069044353181680),(-2719696793371279,-1359848396685640),(-3767261088295421,-3229080932824647)]),((256,9061,2,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17149264947399456,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((256,9061,3,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16451179623271295,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((256,9061,4,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16765591405640748,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((256,9061,5,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12464770494804265,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((256,9061,6,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16904470888933808,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((256,9061,7,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12447612861087894,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-13182321457385831),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L9008S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9008S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9008S2O0.localLedger at h
  simp at h
theorem linksP256L9008S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9008S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9008S3O0.localLedger at h
  simp at h
theorem linksP256L9012S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9012S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9012S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L9012S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9012S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9012S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L9012S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9012S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9012S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L9012S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9012S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9012S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L9012S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9012S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9012S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L9012S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9012S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9012S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L9050S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9050S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9050S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L9061S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9061S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9061S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L9061S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9061S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9061S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L9061S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9061S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9061S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L9061S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9061S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9061S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L9061S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9061S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9061S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L9061S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9061S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9061S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L9061S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9061S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9061S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0023
