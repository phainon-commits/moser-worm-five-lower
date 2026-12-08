import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0060
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0060
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,17918,0,0),[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(1614540466412322,2152720621883097),(-20620479572317871,-16318180760227671),(1644605776948707,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17918,1,0),[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(1076360310941548,1614540466412322),(-21192533282169934,-16318180760227671),(809518790428114,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17947,0,0),[(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-21757574346970227,-10878787173485114),(2554629058389043,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17947,1,0),[(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-10878787173485114),(2438555803608988,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17947,2,0),[(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-21757574346970227,-10878787173485114),(1314770066575436,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17947,5,0),[(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,13224806614830595),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17947,6,0),[(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,0),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17947,7,0),[(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15422491895969299),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17947,8,0),[(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15422491895969299),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17947,9,0),[(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,12457698762525383),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17947,11,0),[(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,16532913831612576),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17947,13,0),[(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,12619138757935778),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17947,14,0),[(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,17947,15,0),[(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L17918S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17918S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17918S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L17918S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17918S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17918S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L17947S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L17947S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L17947S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L17947S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L17947S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L17947S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L17947S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L17947S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L17947S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S10O0.localLedger at h
  simp at h
theorem linksP270L17947S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L17947S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S12O0.localLedger at h
  simp at h
theorem linksP270L17947S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L17947S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L17947S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L17947S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L17947S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0060
