import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0481Block0000
import Cloud.Route.Crop.Target0481
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0481Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((481,257,0,0),[(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,221069929750888758),(16318180760227669,19037877553598947),(-11301783264886261,-10763603109415486),(8159090380113834,10878787173485113),(-14874235206548261,-12916323731298583),(-2719696793371279,0),(-9149062643003164,-8610882487532389)]),((481,1128,0,0),[(61310060517579817,63668139768255964),(198078657056796327,212227132560853208),(198078657056796327,212227132560853208),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4145345122484606),(-10878787173485114,-5439393586742557),(-8610882487532389,-4166118606269800)]),((481,1128,1,0),[(61310060517579817,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1793386694238519),(-5439393586742557,0),(-8610882487532389,0)]),((481,1128,2,0),[(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-532621632666688),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((481,1128,3,0),[(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-238880291722956),(-5439393586742557,0),(-8610882487532389,0)]),((481,1128,4,0),[(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-238691500826576),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((481,1128,5,0),[(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-238861556748506),(-5439393586742557,0),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0481.rows batchQueries = true := by native_decide
theorem linksP481L257S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L257S0O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L257S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP481L605S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L605S0O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L605S0O0.localLedger at h
  simp at h
theorem linksP481L605S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L605S1O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L605S1O0.localLedger at h
  simp at h
theorem linksP481L605S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L605S2O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L605S2O0.localLedger at h
  simp at h
theorem linksP481L605S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L605S3O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L605S3O0.localLedger at h
  simp at h
theorem linksP481L605S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L605S5O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L605S5O0.localLedger at h
  simp at h
theorem linksP481L605S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L605S6O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L605S6O0.localLedger at h
  simp at h
theorem linksP481L605S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L605S11O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L605S11O0.localLedger at h
  simp at h
theorem linksP481L605S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L605S13O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L605S13O0.localLedger at h
  simp at h
theorem linksP481L605S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L605S14O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L605S14O0.localLedger at h
  simp at h
theorem linksP481L1128S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1128S0O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1128S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP481L1128S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1128S1O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1128S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP481L1128S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1128S2O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1128S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP481L1128S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1128S3O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1128S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP481L1128S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1128S4O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1128S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP481L1128S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P481L1128S5O0.localLedger k = some b → Target0481.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P481L1128S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0481Block0000
