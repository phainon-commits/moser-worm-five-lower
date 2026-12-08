import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0024
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0024
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,14025,0,0),[(64847179393594037,66026219018932111),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-11926517561163513,-8610882487532389),(0,679924198342819),(-2152720621883098,0)]),((784,14025,1,0),[(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-359685568703482),(-16318180760227671,-13598483966856393),(-11243919575721923,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]),((784,14025,2,0),[(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-194283846772882),(-13598483966856393,-10878787173485114),(-11407549401415131,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]),((784,14233,0,0),[(63668139768255964,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-15662907014445263,-12916323731298583),(0,679924198342819),(-1076360310941549,0)]),((784,14233,1,0),[(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7485708200661726),(-8159090380113836,-5439393586742557),(-14500155412859762,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]),((784,14234,0,0),[(64847179393594037,66026219018932111),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-12422747226537286,-8610882487532389),(0,679924198342819),(-2152720621883098,0)]),((784,14234,1,0),[(61310060517579817,66026219018932111),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-1135988690583874),(-8159090380113836,-5439393586742557),(-12096516557593733,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]),((784,14234,2,0),[(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-29249618571875),(-10878787173485114,-8159090380113836),(-11329191091354526,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L14025S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L14025S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L14025S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L14025S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L14025S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L14025S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L14025S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L14025S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L14025S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L14025S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L14025S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L14025S3O0.localLedger at h
  simp at h
theorem linksP784L14233S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L14233S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L14233S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L14233S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L14233S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L14233S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L14234S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L14234S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L14234S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L14234S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L14234S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L14234S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L14234S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L14234S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L14234S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0024
