import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0012Block0000
import Cloud.Route.Crop.Target0012
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0012Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((12,367,0,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,538180155470774),(-19037877553598949,-16318180760227671),(2449952432682026,4305441243766194),(-8159090380113836,-5439393586742557),(-6329175169441699,-4305441243766195)]),((12,367,1,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(21222713256085320,24759832132099540),(-21757574346970227,-19881955526415623),(0,538180155470774),(-21556623731596955,-19037877553598949),(2815040159210532,4305441243766194),(-8159090380113836,-5439393586742557),(-5491841427139003,-4305441243766195)]),((12,367,2,0),[(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(592982838040379,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]),((12,367,3,0),[(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-19037877553598949,-16318180760227671),(0,1488615497375402),(-21757574346970227,-16318180760227671),(1313349811396949,4305441243766194),(-8159090380113836,-5439393586742557),(-5826757918467889,-4305441243766195)]),((12,380,0,0),[(4716158501352293,9432317002704587),(0,14148475504056880),(21222713256085320,22991272694092430),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(430774708677540,7274080091003915),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((12,380,1,0),[(0,9432317002704587),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,6991568926090994),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((12,535,1,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16887360092653560),(4843621399236968,5381801554707742),(-21229655192890454,-16318180760227671),(5066625241265547,8610882487532388),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((12,535,2,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16865760828840691),(4305441243766194,4843621399236968),(-21249781599481187,-16318180760227671),(4725549266798300,8313764527732039),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((12,633,0,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5919981710178516,6458161865649291),(-21757574346970227,-16318180760227671),(5132351134515363,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((12,633,1,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,5919981710178516),(-21757574346970227,-16318180760227671),(4772308160145452,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0012.rows batchQueries = true := by native_decide
theorem linksP12L334S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L334S0O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L334S0O0.localLedger at h
  simp at h
theorem linksP12L334S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L334S1O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L334S1O0.localLedger at h
  simp at h
theorem linksP12L367S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L367S0O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L367S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP12L367S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L367S1O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L367S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP12L367S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L367S2O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L367S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP12L367S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L367S3O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L367S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP12L367S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L367S4O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L367S4O0.localLedger at h
  simp at h
theorem linksP12L380S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L380S0O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L380S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP12L380S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L380S1O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L380S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP12L535S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L535S1O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L535S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP12L535S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L535S2O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L535S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP12L535S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L535S4O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L535S4O0.localLedger at h
  simp at h
theorem linksP12L535S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L535S5O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L535S5O0.localLedger at h
  simp at h
theorem linksP12L535S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L535S11O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L535S11O0.localLedger at h
  simp at h
theorem linksP12L633S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L633S0O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L633S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP12L633S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L633S1O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L633S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0012Block0000
