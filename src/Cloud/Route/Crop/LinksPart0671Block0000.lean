import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0671Block0000
import Cloud.Route.Crop.Target0671
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0671Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((671,316,0,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(191004419304767886,198078657056796327),(-24582278870693127,-21757574346970227),(8610882487532388,12532260357956129),(-16318180760227671,-11998366188178730),(14530864197710904,15069044353181679),(0,5439393586742556),(13390898648512077,16510096794460466)]),((671,322,2,0),[(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(9319078212680011,12916323731298582),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17135560313589383)]),((671,322,4,0),[(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,15223795242137534),(-21757574346970227,-16318180760227671),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,16767190363652449)]),((671,322,5,0),[(0,9432317002704587),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-25670645417953275,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-11041360634849724),(15069044353181679,15914215079411941),(0,5439393586742556),(13759963954231477,17221764975064777)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0671.rows batchQueries = true := by native_decide
theorem linksP671L316S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L316S0O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L316S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP671L322S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L322S0O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L322S0O0.localLedger at h
  simp at h
theorem linksP671L322S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L322S1O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L322S1O0.localLedger at h
  simp at h
theorem linksP671L322S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L322S2O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L322S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP671L322S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L322S3O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L322S3O0.localLedger at h
  simp at h
theorem linksP671L322S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L322S4O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L322S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP671L322S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L322S5O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L322S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP671L328S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L328S0O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L328S0O0.localLedger at h
  simp at h
theorem linksP671L328S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L328S1O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L328S1O0.localLedger at h
  simp at h
theorem linksP671L328S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L328S2O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L328S2O0.localLedger at h
  simp at h
theorem linksP671L328S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L328S3O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L328S3O0.localLedger at h
  simp at h
theorem linksP671L351S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L351S0O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L351S0O0.localLedger at h
  simp at h
theorem linksP671L351S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L351S1O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L351S1O0.localLedger at h
  simp at h
theorem linksP671L351S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L351S2O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L351S2O0.localLedger at h
  simp at h
theorem linksP671L351S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L351S3O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L351S3O0.localLedger at h
  simp at h
theorem linksP671L351S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P671L351S4O0.localLedger k = some b → Target0671.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P671L351S4O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0671Block0000
