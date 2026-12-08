import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0414Block0001
import Cloud.Route.Crop.Target0414
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0414Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((414,963,1,0),[(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(2172493225687104,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]),((414,963,2,0),[(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(1770058048168740,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]),((414,963,3,0),[(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(1787790701485534,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]),((414,967,0,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(6458161865649291,8321580614957333),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,9687242798473936)]),((414,967,1,0),[(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,7512538125225809),(-21757574346970227,-16318180760227671),(4461884765605999,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]),((414,967,2,0),[(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,7530791754947497),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]),((414,1150,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(0,5439393586742556),(865819550377769,4305441243766194)]),((414,1600,0,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-21757574346970227,-17295426571145988),(12916323731298582,13992684042240130),(-21201856093686561,-16318180760227671),(10225422953944710,10763603109415485),(0,5439393586742556),(9462231431875460,17221764975064777)]),((414,1600,3,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(12916323731298582,14666132154390785),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,6644419217022289),(8610882487532388,12190330500999532)]),((414,1600,4,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,8779871957070137),(8610882487532388,13340855370028678)]),((414,1600,5,0),[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,9179656856279787),(8610882487532388,14032982972281783)]),((414,1664,0,0),[(0,2358079250676146),(116724922908469264,120262041784483484),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19400927851656032,-16318180760227671),(12916323731298582,13992684042240130),(0,3921856332848153),(8610882487532388,10864925454120038)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0414.rows batchQueries = true := by native_decide
theorem linksP414L963S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L963S1O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L963S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP414L963S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L963S2O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L963S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP414L963S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L963S3O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L963S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP414L967S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L967S0O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L967S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP414L967S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L967S1O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L967S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP414L967S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L967S2O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L967S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP414L1150S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L1150S1O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L1150S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP414L1600S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L1600S0O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L1600S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP414L1600S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L1600S3O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L1600S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP414L1600S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L1600S4O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L1600S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP414L1600S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L1600S5O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L1600S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP414L1664S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L1664S0O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L1664S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP414L1676S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L1676S2O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L1676S2O0.localLedger at h
  simp at h
theorem linksP414L1676S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L1676S3O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L1676S3O0.localLedger at h
  simp at h
theorem linksP414L1676S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P414L1676S4O0.localLedger k = some b → Target0414.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P414L1676S4O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0414Block0001
