import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0481Block0001
import Cloud.Route.Crop.Target0481
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0481Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((481,1142,2,0),[(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,0)]),((481,1142,3,0),[(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1821652726651777),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]),((481,1142,4,0),[(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1218988230276461),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]),((481,1142,5,0),[(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((481,1142,6,0),[(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,0)]),((481,1142,10,0),[(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4167767284021389,-3095295921430067),(10878787173485113,13579513724361997),(-7204535865846030,-4679319996767327),(-5439393586742557,0),(-8610882487532389,-5862976226959171)]),((481,1142,11,0),[(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2650175266355515),(10878787173485113,15189091584272928),(-7855449406613202,-3932436549380740),(-5439393586742557,0),(-8610882487532389,-315597129791376)]),((481,1148,0,0),[(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-198165589363705),(-10878787173485114,-5439393586742557),(-8610882487532389,-2082837726033233)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0481.rows batchQueries = true := by native_decide
theorem linksP481L1142S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1142S0O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1142S0O0.localLedger at h
  simp at h
theorem linksP481L1142S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1142S1O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1142S1O0.localLedger at h
  simp at h
theorem linksP481L1142S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1142S2O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1142S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP481L1142S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1142S3O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1142S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP481L1142S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1142S4O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1142S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP481L1142S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1142S5O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1142S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP481L1142S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1142S6O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1142S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP481L1142S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1142S7O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1142S7O0.localLedger at h
  simp at h
theorem linksP481L1142S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1142S8O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1142S8O0.localLedger at h
  simp at h
theorem linksP481L1142S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1142S9O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1142S9O0.localLedger at h
  simp at h
theorem linksP481L1142S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1142S10O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1142S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP481L1142S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1142S11O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1142S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP481L1148S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1148S0O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1148S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP481L1148S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1148S1O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1148S1O0.localLedger at h
  simp at h
theorem linksP481L1148S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1148S2O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1148S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0481Block0001
