import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0272Block0002
import Cloud.Route.Crop.Target0272
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0272Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((272,683,0,0),[(64847179393594037,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-4686038646835423),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,679924198342819),(-2152720621883098,0)]),((272,709,0,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,11495636347046215),(-8159090380113836,-5939561199630502),(-14399849080231145,-12916323731298583),(-7663595341911279,-5439393586742557),(-16147983605413846,-14735234666497216),(0,1359848396685639),(-4305441243766195,-3219614006119942)]),((272,709,1,0),[(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-16566422774568034,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12942642767520935),(0,1359848396685639),(-4305441243766195,-1452286220189299)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0272.rows batchQueries = true := by native_decide
theorem linksP272L683S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L683S0O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L683S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP272L709S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L709S0O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L709S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP272L709S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P272L709S1O0.localLedger k = some b → Target0272.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P272L709S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0272Block0002
