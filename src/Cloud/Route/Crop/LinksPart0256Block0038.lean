import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0038
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0038
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,12733,2,0),[(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-5023159379965929),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-7713619885420229,-4305441243766195)]),((256,12733,3,0),[(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4629114588697341),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((256,12733,4,0),[(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4629114588697341),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((256,12733,5,0),[(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4629114588697341),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((256,12733,6,0),[(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4629114588697341),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]),((256,12733,7,0),[(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,-4815820138305255),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((256,12733,8,0),[(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-8610882487532389,-4629114588697341),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,12733,9,0),[(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4647111693384254),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-5017865308531962)]),((256,12753,0,0),[(70742377520284405,71921417145622478),(153864671106618575,155633230544625685),(10611356628042660,14148475504056880),(-19037877553598949,-16833538834514751),(-11301783264886261,-10763603109415486),(-16488161809813376,-16318180760227671),(-16140237414054769,-15069044353181680),(-2719696793371279,-1359848396685640),(-6047636061472349,-4305441243766195)]),((256,12753,1,0),[(70742377520284405,73100456770960552),(153864671106618575,155633230544625685),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-16998104958570491,-16318180760227671),(-16959197190453733,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2293288414604465)]),((256,12753,2,0),[(70742377520284405,73100456770960552),(153864671106618575,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-16998104958570491,-16318180760227671),(-16959197190453733,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,12753,3,0),[(70742377520284405,73100456770960552),(153864671106618575,155633230544625685),(7074237752028440,10611356628042660),(-19037877553598949,-16820226194016244),(-11301783264886261,-10763603109415486),(-16998104958570491,-16318180760227671),(-16429795811664600,-15069044353181680),(-5208138429620695,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,12753,4,0),[(70742377520284405,73100456770960552),(153864671106618575,155633230544625685),(7074237752028440,10611356628042660),(-19037877553598949,-16820226194016244),(-11301783264886261,-10763603109415486),(-16998104958570491,-16318180760227671),(-16429795811664600,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,12762,0,0),[(70742377520284405,75458536021636699),(154748950825622130,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-17025818759597440,-15069044353181680),(-2719696793371279,0),(-7534779422201556,-4305441243766195)]),((256,12767,0,0),[(66026219018932111,66615738831601147),(155633230544625685,157401789982632795),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-13185413809033971,-12916323731298583),(-16998104958570491,-16318180760227671),(-16693252786986072,-15069044353181680),(-4327711363779557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,12767,1,0),[(66026219018932111,66615738831601147),(155633230544625685,157401789982632795),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-13185413809033971,-12916323731298583),(-16998104958570491,-16318180760227671),(-16457645351184318,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L12733S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12733S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12733S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L12733S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12733S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12733S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L12733S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12733S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12733S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L12733S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12733S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12733S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L12733S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12733S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12733S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L12733S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12733S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12733S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L12733S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12733S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12733S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L12733S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12733S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12733S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L12753S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12753S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12753S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L12753S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12753S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12753S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L12753S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12753S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12753S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L12753S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12753S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12753S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L12753S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12753S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12753S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L12762S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12762S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12762S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L12767S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12767S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12767S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP256L12767S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12767S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12767S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0038
