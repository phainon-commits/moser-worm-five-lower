import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0014
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,2867,7,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-529528200154640),(-5439393586742557,0),(0,4305441243766194)]),((898,2920,1,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-1204818824984843),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((898,2920,2,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-2625989134916684),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((898,2934,1,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-1513922124401521),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((898,2934,2,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(-6799241983428197,-5439393586742557),(-3995600795162508,-2152720621883098),(-10745513771008205,-5439393586742557),(-4305441243766195,-2984750925264601),(-2719696793371279,0),(2152720621883097,4040337752420956)]),((898,2934,3,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-7593519331709394,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((898,2961,0,0),[(61310060517579817,62489100142917890),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-994559809613752),(-2719696793371279,0),(0,4305441243766194)]),((898,2961,1,0),[(61310060517579817,62489100142917890),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-1147313982638815),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((898,2961,3,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-795255710264247),(-5439393586742557,0),(0,4305441243766194)]),((898,2961,4,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-1329915852266268),(-5439393586742557,0),(0,4305441243766194)]),((898,2969,0,0),[(60131020892241743,61310060517579817),(339563412097365133,346637649849393573),(225491328345906533,226375608064910089),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1341929294344272),(-2719696793371279,0),(0,2152720621883097)]),((898,3029,0,0),[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1614540466412324),(-5439393586742557,-2719696793371279),(-4305441243766195,-1263885875969613),(-5439393586742557,0),(0,4305441243766194)]),((898,3087,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-538497929460481),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((898,3170,1,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-914310708285592),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((898,3170,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-1231510398968372),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((898,3170,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1974068228984862),(-2719696793371279,-1359848396685640),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L2867S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2867S7O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2867S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L2920S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2920S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2920S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L2920S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2920S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2920S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L2934S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2934S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2934S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L2934S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2934S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2934S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L2934S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2934S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2934S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L2961S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2961S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2961S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L2961S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2961S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2961S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L2961S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2961S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2961S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L2961S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2961S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2961S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L2969S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2969S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2969S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L3029S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3029S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3029S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L3087S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3087S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3087S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L3170S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3170S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3170S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP898L3170S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3170S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3170S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP898L3170S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3170S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3170S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0014
