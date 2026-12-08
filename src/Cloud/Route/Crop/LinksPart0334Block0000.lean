import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0334Block0000
import Cloud.Route.Crop.Target0334
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0334Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((334,193,0,0),[(10611356628042660,11790396253380733),(127336279536511924,134410517288540364),(0,7074237752028440),(1359848396685639,2039772595028458),(2690900777353871,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4252125109361591)]),((334,193,1,0),[(10611356628042660,11790396253380733),(127336279536511924,134410517288540364),(0,7074237752028440),(1359848396685639,2039772595028458),(2690900777353871,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2449772288696932)]),((334,250,4,0),[(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3518894414317370,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((334,251,1,0),[(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(3518893693741430,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((334,303,1,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,7730264469067050),(-2719696793371279,0),(0,4305441243766194)]),((334,303,2,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,7730264469067050),(-2719696793371279,0),(0,4305441243766194)]),((334,313,1,0),[(4716158501352293,5895198126690366),(127336279536511924,130873398412526144),(0,7074237752028440),(2039772595028458,2719696793371278),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6438073649583398),(-2719696793371279,0),(0,2152720621883097)]),((334,328,2,0),[(8253277377366513,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(3399620991714097,4079545190056917),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6263444952736241),(-2719696793371279,0),(0,2152720621883097)]),((334,328,4,0),[(7074237752028440,8253277377366513),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,3399620991714097),(3498171010560032,3767261088295419),(-2719696793371279,0),(4305441243766194,6449881727518393),(-2719696793371279,0),(0,2152720621883097)]),((334,352,0,0),[(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(3229080932824645,3831984660412168),(-4249526239642623,-4079545190056918),(4305441243766194,5381801554707742),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]),((334,377,0,0),[(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(4036351166030806,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,5919981710178516),(-1359848396685640,0),(177367605996538,2152720621883097)]),((334,449,7,0),[(16506554754733027,18864634005409174),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(6458161865649291,7852004333042249),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((334,449,11,0),[(16506554754733027,18864634005409174),(134410517288540364,137947636164554584),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4808991240118280,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]),((334,452,1,0),[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,5841167275547653),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((334,465,0,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(0,2719696793371278),(6458161865649291,8334980445144626),(-2719696793371279,0),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((334,523,0,0),[(0,4716158501352293),(134410517288540364,135294797007543919),(0,7074237752028440),(0,1359848396685639),(5381801554707742,5919981710178516),(-2719696793371279,0),(4752821624989775,6458161865649291),(-2719696793371279,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0334.rows batchQueries = true := by native_decide
theorem linksP334L193S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L193S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L193S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP334L193S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L193S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L193S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP334L250S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L250S4O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L250S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP334L251S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L251S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L251S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP334L303S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L303S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L303S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP334L303S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L303S2O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L303S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP334L313S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L313S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L313S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP334L328S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L328S2O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L328S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP334L328S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L328S4O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L328S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP334L352S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L352S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L352S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP334L377S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L377S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L377S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP334L449S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L449S7O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L449S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP334L449S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L449S11O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L449S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP334L452S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L452S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L452S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP334L465S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L465S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L465S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP334L523S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L523S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L523S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0334Block0000
