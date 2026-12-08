import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0638Block0002
import Cloud.Route.Crop.Target0638
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0638Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((638,2873,6,0),[(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(10763603109415485,12631844673492486),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(591151854575876,2152720621883097)]),((638,2873,7,0),[(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,14809458311811925),(2719696793371278,5439393586742556),(0,2152720621883097)]),((638,2873,8,0),[(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,11804270411726287),(13598483966856391,16318180760227669),(12916323731298582,14391817540799678),(2719696793371278,5439393586742556),(49036633894690,2152720621883097)]),((638,2901,11,0),[(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12897807811934597),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,2910,1,0),[(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,12663307901353207),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]),((638,2910,2,0),[(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,11119234717878395),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]),((638,2910,3,0),[(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,12663302136745684),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]),((638,2910,5,0),[(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(1434115456700755,4305441243766194)]),((638,2910,7,0),[(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(565629775343582,4305441243766194)]),((638,2914,0,0),[(0,4716158501352293),(259536097527543402,259978237387045180),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(9441978924495160,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15338134430917066),(2719696793371278,4819431664918437),(3119361716686854,4305441243766194)]),((638,2914,2,0),[(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(16635619682122655,19037877553598947),(10763603109415485,12097278206362714),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]),((638,2914,4,0),[(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5221348748335668),(2152720621883097,4305441243766194)]),((638,2914,5,0),[(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(16639257870045630,19037877553598947),(10763603109415485,12095258432001831),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,4499544946553982),(2152720621883097,4305441243766194)]),((638,2914,6,0),[(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(19037877553598947,20866213261809774),(9280341491277102,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5137476591179281),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0638.rows batchQueries = true := by native_decide
theorem linksP638L2873S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2873S6O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2873S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP638L2873S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2873S7O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2873S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP638L2873S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2873S8O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2873S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP638L2901S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2901S11O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2901S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP638L2910S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2910S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2910S0O0.localLedger at h
  simp at h
theorem linksP638L2910S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2910S1O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2910S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP638L2910S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2910S2O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2910S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP638L2910S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2910S3O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2910S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP638L2910S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2910S5O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2910S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP638L2910S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2910S7O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2910S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP638L2914S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2914S0O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2914S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP638L2914S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2914S2O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2914S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP638L2914S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2914S3O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2914S3O0.localLedger at h
  simp at h
theorem linksP638L2914S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2914S4O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2914S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP638L2914S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2914S5O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2914S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP638L2914S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P638L2914S6O0.localLedger k = some b → Target0638.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P638L2914S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0638Block0002
