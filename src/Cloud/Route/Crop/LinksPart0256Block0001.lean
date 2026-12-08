import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0001
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,790,1,0),[(66026219018932111,70742377520284405),(141484755040568805,148558992792597245),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-10630991195651845,-8610882487532389),(-8839014578456656,-8159090380113836),(-2152720621883098,0)]),((256,790,2,0),[(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-10675455054628889,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((256,1998,0,0),[(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-9472969454538992),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((256,2008,0,0),[(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12469173934375923,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((256,3100,0,0),[(68384298269608258,70742377520284405),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6329492943431405),(-19037877553598949,-16318180760227671),(-14374170636019789,-12916323731298583),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]),((256,3287,2,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-10477636782868445),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((256,3287,4,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-9004901338067123,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((256,3287,5,0),[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-10728975832600560,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L790S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L790S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L790S0O0.localLedger at h
  simp at h
theorem linksP256L790S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L790S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L790S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L790S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L790S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L790S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L974S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L974S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L974S0O0.localLedger at h
  simp at h
theorem linksP256L1998S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L1998S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L1998S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L2008S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L2008S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L2008S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L2008S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L2008S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L2008S1O0.localLedger at h
  simp at h
theorem linksP256L3100S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3100S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3100S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L3100S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3100S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3100S1O0.localLedger at h
  simp at h
theorem linksP256L3100S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3100S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3100S4O0.localLedger at h
  simp at h
theorem linksP256L3119S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3119S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3119S0O0.localLedger at h
  simp at h
theorem linksP256L3119S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3119S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3119S1O0.localLedger at h
  simp at h
theorem linksP256L3119S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3119S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3119S2O0.localLedger at h
  simp at h
theorem linksP256L3287S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3287S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3287S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L3287S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3287S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3287S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L3287S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L3287S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L3287S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0001
