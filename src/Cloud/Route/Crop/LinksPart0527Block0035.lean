import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0035
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0035
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2627,1,0),[(0,4716158501352293),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,14449552967446627),(-5439393586742557,-2719696793371279),(369788043387600,2152720621883097)]),((527,2631,0,0),[(4716158501352293,9432317002704587),(315245719824767369,315687859684269147),(3537118876014220,7074237752028440),(-19037877553598949,-17775076504707575),(10763603109415485,11436742094487717),(-16203557304239658,-14958332363542032),(14307251469012705,14890377548764638),(-4079545190056918,-2719696793371279),(1300323239546772,2152720621883097)]),((527,2631,1,0),[(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11550818633336981),(-16318180760227671,-14958332363542032),(14294448996279986,15069044353181679),(-4079545190056918,-2719696793371279),(1159873621279626,2152720621883097)]),((527,2631,2,0),[(4716158501352293,9432317002704587),(315245719824767369,315687859684269147),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11571321180568593),(-16318180760227671,-14958332363542032),(14254068641157072,15069044353181679),(-5439393586742557,-4079545190056918),(1147472509345698,2152720621883097)]),((527,2631,3,0),[(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11585658480054320),(-16318180760227671,-14958332363542032),(14242462324485383,15069044353181679),(-5439393586742557,-4079545190056918),(1119968125701421,2152720621883097)]),((527,2631,4,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12856408562431986),(-14958332363542032,-13598483966856393),(13001825831232107,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((527,2631,5,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12559371307136959),(-16318180760227671,-14958332363542032),(13229007572563005,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2631,9,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12752281015591538),(-16318180760227671,-13598483966856393),(13186403520088080,15069044353181679),(-2719696793371279,-1359848396685640),(148660581107768,2152720621883097)]),((527,2631,13,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12581451195102061),(-16318180760227671,-14958332363542032),(13484158469019725,15069044353181679),(-5439393586742557,-2719696793371279),(448787666035142,2152720621883097)]),((527,2632,0,0),[(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12477338059780420),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(3116196226580768,4305441243766194)]),((527,2632,3,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16560077382837054),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((527,2632,4,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,11911995073661109),(-14555610216655411,-13598483966856393),(15069044353181679,15145223641598578),(-1359848396685640,0),(2152720621883097,3182795457870324)]),((527,2632,5,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17180919848460318),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((527,2632,6,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17187548426535867),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]),((527,2632,7,0),[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12484154708176408),(-16318180760227671,-13598483966856393),(15069044353181679,15669934071015842),(-2719696793371279,-1359848396685640),(4305441243766194,5900866271632136)]),((527,2635,0,0),[(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12918559768513574),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(278382264774548,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2627S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2627S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2627S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2631S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2631S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2631S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2631S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2631S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2631S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2631S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2631S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2631S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2631S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2631S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2631S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2631S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2631S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2631S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2631S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2631S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2631S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2631S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2631S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2631S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2631S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2631S13O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2631S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2632S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2632S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2632S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2632S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2632S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2632S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2632S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2632S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2632S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L2632S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2632S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2632S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L2632S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2632S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2632S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L2632S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2632S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2632S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L2635S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2635S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2635S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0035
