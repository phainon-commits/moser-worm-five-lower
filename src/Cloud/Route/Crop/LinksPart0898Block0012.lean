import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0012
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,2459,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-20066090781644205,-16318180760227671),(-7711622448913498,-5665041221896387),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2459,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-7952182403153478,-4947707873248814),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2490,0,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(218417090593878093,219301370312881648),(-16318180760227671,-14958332363542032),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-71883214660356),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((898,2632,1,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-8116114150165705,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((898,2632,2,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-8169041894138443,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((898,2632,3,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-7657157716459930,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((898,2632,4,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-7710328294524577,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((898,2632,5,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8474983306328738,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((898,2632,6,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-280298996775957),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((898,2632,8,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-229183501293272),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((898,2632,10,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-644320270912701),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((898,2632,14,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-710895002620283),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((898,2632,15,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-248649860322618),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((898,2696,2,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-340456279158521),(-5439393586742557,0),(0,1076360310941548)]),((898,2696,4,0),[(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-4396425485454124),(-5439393586742557,0),(0,1076360310941548)]),((898,2703,0,0),[(73100456770960552,74279496396298625),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-1149447607998278),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L2459S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2459S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2459S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L2459S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2459S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2459S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L2490S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2490S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2490S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L2632S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2632S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2632S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L2632S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2632S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2632S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L2632S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2632S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2632S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L2632S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2632S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2632S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L2632S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2632S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2632S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L2632S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2632S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2632S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L2632S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2632S8O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2632S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L2632S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2632S10O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2632S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L2632S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2632S14O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2632S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L2632S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2632S15O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2632S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L2696S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2696S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2696S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP898L2696S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2696S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2696S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP898L2703S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2703S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2703S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0012
