import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0284Block0000
import Cloud.Route.Crop.Target0284
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0284Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((284,277,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(5647804324826574,8610882487532388),(0,1359848396685639),(-269090077735388,0)]),((284,277,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(5539461408734907,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((284,277,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(5693258255145699,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((284,277,3,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(5693258255145699,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((284,288,0,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,7147072096328604),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(-1614540466412324,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0284.rows batchQueries = true := by native_decide
theorem linksP284L277S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P284L277S0O0.localLedger k = some b → Target0284.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P284L277S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP284L277S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P284L277S1O0.localLedger k = some b → Target0284.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P284L277S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP284L277S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P284L277S2O0.localLedger k = some b → Target0284.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P284L277S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP284L277S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P284L277S3O0.localLedger k = some b → Target0284.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P284L277S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP284L288S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P284L288S0O0.localLedger k = some b → Target0284.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P284L288S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0284Block0000
