import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0765Block0001
import Cloud.Route.Crop.Target0765
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0765Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((765,51,2,0),[(0,4716158501352293),(254672559073023850,268821034577080730),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4805454653402899,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,51,4,0),[(0,4716158501352293),(254672559073023850,268821034577080730),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4805264421354639,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,51,5,0),[(0,4716158501352293),(254672559073023850,268821034577080730),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4069916674197585,0)]),((765,51,7,0),[(0,4716158501352293),(254672559073023850,268821034577080730),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-3972574790987688,0)]),((765,51,8,0),[(0,4716158501352293),(254672559073023850,268821034577080730),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(533631880135100,4305441243766194),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,51,10,0),[(0,4716158501352293),(254672559073023850,268821034577080730),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4071365031837747),(10878787173485113,16318180760227669),(594793645378553,4305441243766194),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,51,14,0),[(0,4716158501352293),(254672559073023850,268821034577080730),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-3791981166506072,0)]),((765,51,16,0),[(0,4716158501352293),(254672559073023850,268821034577080730),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-3890916243120147,0)]),((765,65,4,0),[(0,4716158501352293),(247598321320995409,254672559073023850),(219301370312881648,226375608064910089),(19037877553598947,21757574346970226),(75660473739,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((765,225,0,0),[(0,4716158501352293),(297117985585194491,311266461089251372),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(863420032496306,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((765,225,2,0),[(0,4716158501352293),(297117985585194491,311266461089251372),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(3697364501502689,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((765,225,4,0),[(0,4716158501352293),(282969510081137611,297117985585194491),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(2739995777899732,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,14568752080656048),(2719696793371278,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0765.rows batchQueries = true := by native_decide
theorem linksP765L51S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L51S2O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L51S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP765L51S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L51S4O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L51S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP765L51S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L51S5O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L51S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP765L51S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L51S7O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L51S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP765L51S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L51S8O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L51S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP765L51S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L51S10O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L51S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP765L51S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L51S14O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L51S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP765L51S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L51S16O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L51S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP765L65S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L65S4O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L65S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP765L215S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L215S0O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L215S0O0.localLedger at h
  simp at h
theorem linksP765L215S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L215S1O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L215S1O0.localLedger at h
  simp at h
theorem linksP765L225S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L225S0O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L225S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP765L225S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L225S2O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L225S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP765L225S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L225S4O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L225S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP765L225S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P765L225S5O0.localLedger k = some b → Target0765.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P765L225S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0765Block0001
