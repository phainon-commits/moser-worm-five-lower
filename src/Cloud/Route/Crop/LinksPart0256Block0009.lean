import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0009
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,6412,2,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16274231392472057,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-8178610422050739),(-14497249330092212,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-641971193347065)]),((256,6412,3,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16594130360627498,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6412,5,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16635667240134721,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6412,8,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16638571161174450,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,0,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-19037877553598949,-16318180760227671),(-15067513129308374,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,1,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10225422953944712,-9687242798473938),(-19037877553598949,-16318180760227671),(-15528668040208246,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,2,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-10225422953944712),(-19037877553598949,-16318180760227671),(-15949707047355322,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,4,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9430655073592100),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,5,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8998568196127128),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,6,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9705849510406410),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,7,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16133392663197106,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,8,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-20510385656691082,-16318180760227671),(-10763603109415486,-8922898354900079),(-13598483966856393,-10878787173485114),(-14892441998833824,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,10,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8764071167849500),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6443,11,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-9112546016072561),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L6412S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6412S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6412S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L6412S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6412S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6412S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L6412S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6412S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6412S4O0.localLedger at h
  simp at h
theorem linksP256L6412S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6412S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6412S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L6412S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6412S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6412S7O0.localLedger at h
  simp at h
theorem linksP256L6412S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6412S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6412S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L6443S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L6443S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L6443S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L6443S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L6443S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L6443S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L6443S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L6443S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L6443S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L6443S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6443S11O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6443S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0009
