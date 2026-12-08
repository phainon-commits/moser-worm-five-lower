import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0737Block0011
import Cloud.Route.Crop.Target0737
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0737Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((737,2512,7,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2843916519445292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((737,2512,8,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2844090898822863),(-5439393586742557,0),(-8610882487532389,0)]),((737,2512,9,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-608450721176561),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((737,2512,10,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-608625100554133),(-5439393586742557,0),(-8610882487532389,0)]),((737,2512,11,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,16613987271816530),(-7750006088105622,-3238709268539993),(-10878787173485114,-5439393586742557),(-8610882487532389,-3857771191014580)]),((737,2512,12,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,19962099423656488),(-8610882487532389,-1725331178973458),(-5439393586742557,0),(-8610882487532389,-868965584933465)]),((737,2512,13,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,19962099423656488),(-8610882487532389,-1725331178973458),(-5439393586742557,0),(-8610882487532389,0)]),((737,2543,1,0),[(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-14415989260719701,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]),((737,2543,2,0),[(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]),((737,2543,3,0),[(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-15573193868716162,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]),((737,2543,5,0),[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2165972013426672),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]),((737,2543,6,0),[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1716100601177199),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]),((737,2543,7,0),[(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((737,2543,8,0),[(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3886669168527551),(-5439393586742557,0),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0737.rows batchQueries = true := by native_decide
theorem linksP737L2512S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S7O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP737L2512S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S8O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP737L2512S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S9O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP737L2512S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S10O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP737L2512S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S11O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP737L2512S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S12O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP737L2512S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2512S13O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2512S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP737L2543S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2543S0O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2543S0O0.localLedger at h
  simp at h
theorem linksP737L2543S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2543S1O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2543S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP737L2543S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2543S2O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2543S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP737L2543S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2543S3O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2543S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP737L2543S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2543S4O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2543S4O0.localLedger at h
  simp at h
theorem linksP737L2543S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2543S5O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2543S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP737L2543S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2543S6O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2543S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP737L2543S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2543S7O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2543S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP737L2543S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P737L2543S8O0.localLedger k = some b → Target0737.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P737L2543S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0737Block0011
