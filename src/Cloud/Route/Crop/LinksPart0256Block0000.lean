import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0000
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,14,2,0),[(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-10585628057901208,0),(-21757574346970227,0),(-17221764975064777,0)]),((256,14,4,0),[(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-10585546632819945,0),(-21757574346970227,0),(-15056441479984447,0)]),((256,14,6,0),[(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(0,28296951008113761),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-8108091978221462,0),(-21757574346970227,0),(-17221764975064777,0)]),((256,185,1,0),[(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-5439393586742557,0),(-4290068476654143,0)]),((256,345,0,0),[(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15496197447182875,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((256,345,1,0),[(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15442123266888992,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((256,345,2,0),[(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9447618872380509),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((256,345,3,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10293313457319426,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-10325406468552038),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((256,654,0,0),[(73100456770960552,75458536021636699),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11154246782245484,-10763603109415486),(-19037877553598949,-16318180760227671),(-15476176965255377,-13450903889371221),(-8839014578456656,-8159090380113836),(-4305441243766195,-2160494915703849)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L14S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L14S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L14S0O0.localLedger at h
  simp at h
theorem linksP256L14S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L14S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L14S1O0.localLedger at h
  simp at h
theorem linksP256L14S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L14S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L14S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L14S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L14S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L14S3O0.localLedger at h
  simp at h
theorem linksP256L14S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L14S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L14S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L14S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L14S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L14S5O0.localLedger at h
  simp at h
theorem linksP256L14S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L14S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L14S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L14S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L14S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L14S7O0.localLedger at h
  simp at h
theorem linksP256L14S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L14S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L14S8O0.localLedger at h
  simp at h
theorem linksP256L14S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L14S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L14S9O0.localLedger at h
  simp at h
theorem linksP256L185S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L185S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L185S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L345S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L345S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L345S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L345S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L345S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L345S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L345S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L345S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L345S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L345S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L345S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L345S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L654S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L654S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L654S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0000
