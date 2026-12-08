import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0008
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,6405,16,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-16891559609234092,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6405,17,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9822218201322021),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6405,18,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-15438552813104413,-10878787173485114),(-12916323731298583,-10873003830987629),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6405,19,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10547569398458194),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6405,20,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16763566587248282,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6405,22,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-15248454071393253,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6405,23,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12796616612051194,-10763603109415486),(-21757574346970227,-16318180760227671),(-15300348509467488,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6405,25,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16489220988891738,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6405,26,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16276643160144507,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6405,28,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12692562563956665,-11118964501900751),(-19437171380305229,-16318180760227671),(-17221764975064777,-13278169586671322),(-5439393586742557,-2719696793371279),(-2152720621883098,-694240330910297)]),((256,6412,1,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-14714252215689313,-13598483966856393),(-11741361249827415,-11301783264886261),(-10878787173485114,-9754815527858944),(-13902405244397833,-13229754089237238),(-5439393586742557,-2719696793371279),(-2152720621883098,-687021601139577)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L6405S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S14O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S14O0.localLedger at h
  simp at h
theorem linksP256L6405S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S16O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L6405S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S17O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L6405S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S18O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L6405S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S19O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L6405S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S20O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L6405S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S22O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L6405S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S23O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L6405S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S25O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L6405S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S26O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L6405S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S27O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S27O0.localLedger at h
  simp at h
theorem linksP256L6405S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S28O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L6405S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S29O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S29O0.localLedger at h
  simp at h
theorem linksP256L6405S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6405S30O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6405S30O0.localLedger at h
  simp at h
theorem linksP256L6412S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6412S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6412S0O0.localLedger at h
  simp at h
theorem linksP256L6412S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6412S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6412S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0008
