import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0033
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0033
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,10364,1,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-10878787173485114,-8159090380113836),(-11361957120515453,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((256,10388,0,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(-8159090380113836,-5439393586742557),(-11397131314469127,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((256,10388,2,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-11428679570290813,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((256,10388,5,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12231764338147281,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((256,10388,6,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12376858788926113,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((256,10388,8,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12863667644455367,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((256,10388,9,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12377498660361169,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((256,10388,10,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12377498660361169,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((256,10589,1,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16790794269731453,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]),((256,10589,5,0),[(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15883327591727583,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]),((256,10589,6,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-16072231618529594,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]),((256,11453,3,0),[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-16039175197264694,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((256,11453,5,0),[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-16068333302692142,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L10364S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10364S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10364S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L10388S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10388S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10388S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L10388S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10388S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10388S1O0.localLedger at h
  simp at h
theorem linksP256L10388S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10388S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10388S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L10388S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10388S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10388S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L10388S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10388S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10388S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L10388S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10388S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10388S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L10388S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10388S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10388S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L10388S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10388S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10388S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L10589S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10589S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10589S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L10589S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10589S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10589S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L10589S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10589S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10589S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L10589S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10589S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10589S7O0.localLedger at h
  simp at h
theorem linksP256L11453S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11453S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11453S2O0.localLedger at h
  simp at h
theorem linksP256L11453S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11453S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11453S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L11453S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L11453S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L11453S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0033
