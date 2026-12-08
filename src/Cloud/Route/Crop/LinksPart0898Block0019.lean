import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0019
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,3713,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-86760225525426),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((898,3713,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-4305441243766195,-296919801416745),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((898,3713,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-4305441243766195,-393610283976539),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((898,3723,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-1614540466412324,-1076360310941549),(-20077768435333991,-16318180760227671),(-8065493690354060,-5988227457491838),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((898,3723,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-2152720621883098,-1614540466412324),(-20037463740684817,-16318180760227671),(-8548415038684969,-6335410313053800),(-8159090380113836,-5439393586742557),(4305441243766194,6419477746290030)]),((898,3723,2,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(-8610882487532389,-5679336727977572),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((898,3723,4,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4321228342043963),(-5439393586742557,0),(4305441243766194,6458161865649291)]),((898,3807,1,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,-599656812400172),(-5439393586742557,0),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L3713S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3713S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3713S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L3713S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3713S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3713S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L3713S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3713S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3713S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L3723S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3723S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3723S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L3723S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3723S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3723S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L3723S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3723S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3723S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L3723S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3723S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3723S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L3807S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3807S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3807S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0019
