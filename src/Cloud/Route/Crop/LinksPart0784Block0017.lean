import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0017
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,11436,8,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2325519055841690)]),((784,11444,0,0),[(70742377520284405,75458536021636699),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8879972565267777,-8610882487532389),(-8159090380113836,-6799241983428197),(-9687242798473938,-9418152720738551),(0,1663512969048320),(-3293957987616695,-2152720621883098)]),((784,11456,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10275736448405754,-8610882487532389),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1614540466412324)]),((784,11536,4,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-2152720621883098,-308887847210504)]),((784,11543,3,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-733411559605255)]),((784,11543,4,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-854932368494578)]),((784,11543,6,0),[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-347246986820655)]),((784,11578,1,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6674658906936245),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]),((784,11616,6,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-422727316575384)]),((784,11616,7,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-799849381884165)]),((784,11646,13,0),[(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-8072702332061615,-7534522176590841),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-156143762248607)]),((784,11646,14,0),[(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-180850870092331)]),((784,11646,17,0),[(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-191142856248769)]),((784,11646,18,0),[(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-821017020708747)]),((784,11649,10,0),[(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(0,3537118876014220),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-9507763904972088,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]),((784,11650,2,0),[(68384298269608258,69563337894946331),(342658391113877575,343100530973379353),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-7669067215458535,-7534522176590841),(-5281073685154005,-4079545190056918),(-9424936582929251,-8610882487532389),(0,1199451254804959),(-3004633056611547,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L11436S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11436S8O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11436S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L11444S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11444S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11444S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L11456S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11456S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11456S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L11536S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11536S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11536S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L11543S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11543S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11543S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L11543S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11543S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11543S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L11543S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11543S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11543S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L11578S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11578S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11578S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L11616S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11616S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11616S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L11616S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11616S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11616S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L11646S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11646S13O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11646S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L11646S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11646S14O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11646S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L11646S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11646S17O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11646S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L11646S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11646S18O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11646S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L11649S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11649S10O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11649S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L11650S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11650S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11650S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0017
