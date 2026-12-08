import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0030
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0030
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8486,8,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9592389063986171),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(291986738528908,2152720621883097)]),((270,8486,9,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9625599688502311),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,8486,12,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9625602570806073),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((270,8486,13,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9625583115255682),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6142065376731233)]),((270,8488,0,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2295643977353565,4305441243766194)]),((270,8488,1,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2351040414498043,4305441243766194)]),((270,8489,0,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9149062643003162),(-12907145034970032,-10878787173485114),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(1215191515646603,2152720621883097)]),((270,8489,6,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(389802760707574,2152720621883097)]),((270,8493,0,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4265889550974716)]),((270,8493,1,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-14043911226993574),(8610882487532388,8906412297960143),(-16258773597399041,-14958332363542032),(9418152720738549,9687242798473936),(-5439393586742557,-3198870065948303),(2152720621883097,3409673116154382)]),((270,8493,8,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6080560617340159)]),((270,8493,12,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6130812862846270)]),((270,8495,0,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8610882487532388,9109289733397988),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,3899001105171203)]),((270,8495,1,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9432767802249293),(-16114346399941001,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((270,8495,2,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9398266626223933),(-15785599479813643,-13598483966856393),(8643579341403038,9687242798473936),(-2719696793371279,-365956020536663),(4305441243766194,5661306476797402)]),((270,8496,0,0),[(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(3138932559227555,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8486S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8486S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8486S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8486S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8486S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8486S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8486S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8486S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8486S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8486S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8486S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8486S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8488S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8488S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8488S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8488S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8488S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8488S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8489S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8489S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8489S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8489S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8489S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8489S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8493S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8493S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8493S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8493S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8493S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8493S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8493S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8493S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8493S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8493S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8493S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8493S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8495S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8495S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8495S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8495S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8495S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8495S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8495S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8495S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8495S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8496S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8496S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8496S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0030
