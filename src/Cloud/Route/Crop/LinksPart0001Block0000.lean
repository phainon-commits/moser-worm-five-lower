import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0001Block0000
import Cloud.Route.Crop.Target0001
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0001Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((1,1621,0,0),[(58951981266903670,61310060517579817),(77816615272312842,84890853024341283),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-7999413273741578,-4305441243766195),(-3399620991714099,-2719696793371279),(-2152720621883098,0)]),((1,1629,0,0),[(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(0,7074237752028440),(-2719696793371279,0),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-949644149522090),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((1,1816,1,0),[(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-3978239238455010,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-1227691346484362),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((1,1836,0,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,8842797190035550),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,-398897149651101),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0001.rows batchQueries = true := by native_decide
theorem linksP1L1621S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1L1621S0O0.localLedger k = some b → Target0001.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1L1621S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP1L1629S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1L1629S0O0.localLedger k = some b → Target0001.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1L1629S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP1L1816S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1L1816S1O0.localLedger k = some b → Target0001.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1L1816S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP1L1836S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P1L1836S0O0.localLedger k = some b → Target0001.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P1L1836S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0001Block0000
