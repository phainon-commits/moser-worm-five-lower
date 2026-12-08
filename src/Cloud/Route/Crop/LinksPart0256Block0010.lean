import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0010
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,6443,12,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-15353660320416449,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,13,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-16518105996037782,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,14,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9556041051825618),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,15,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9718482647793140),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,16,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16416362834984049,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,17,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-19935192397466786,-16318180760227671),(-10763603109415486,-9114244413564035),(-13598483966856393,-10878787173485114),(-14846075098798239,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,18,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-19294534814059032,-16318180760227671),(-10763603109415486,-9388706745222920),(-16318180760227671,-13598483966856393),(-14514817692094600,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,20,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8684091561923042),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,23,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16310461230178387,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,24,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16810427802378967,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,25,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-9310198555366717),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,26,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-9160706429623751),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6459,0,0),[(58951981266903670,61310060517579817),(155633230544625685,157401789982632795),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14288647639383994,-12916323731298583),(-4419507289228328,-4079545190056918),(-2152720621883098,0)]),((256,6459,1,0),[(58951981266903670,61310060517579817),(155633230544625685,157401789982632795),(3537118876014220,5305678314021330),(-21757574346970227,-20397725950284588),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14288664212630622,-12916323731298583),(-4419507289228328,-4079545190056918),(-2152720621883098,0)]),((256,6459,2,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14341101964963903,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,6459,3,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-14282328908962808,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L6443S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S12O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L6443S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S13O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L6443S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S14O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L6443S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S15O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L6443S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S16O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L6443S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S17O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L6443S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S18O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L6443S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S20O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L6443S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S23O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L6443S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S24O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L6443S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S25O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L6443S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S26O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L6459S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6459S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6459S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L6459S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6459S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6459S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L6459S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6459S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6459S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP256L6459S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6459S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6459S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0010
