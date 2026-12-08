import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0380Block0000
import Cloud.Route.Crop.Target0380
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0380Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((380,149,0,0),[(5305678314021329,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-1984928028982319,0)]),((380,149,1,0),[(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2151687315984594,0)]),((380,149,2,0),[(5305678314021329,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-1897141703317792,0)]),((380,149,3,0),[(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-2060525812615330,0)]),((380,150,0,0),[(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4703695639678477,6179226919128473),(0,2719696793371278),(-1256398371373133,0)]),((380,150,1,0),[(5895198126690366,6484717939359403),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4703998281573437,6192525868684113),(0,2719696793371278),(-1258325191437707,0)]),((380,150,2,0),[(5895198126690366,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-1626256310626950,0)]),((380,150,3,0),[(5895198126690366,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4893297183990775,6434370609825789),(0,2719696793371278),(-1666138027199122,0)]),((380,150,4,0),[(5895198126690366,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4892842500572396,6436827773782482),(0,2719696793371278),(-1624170243279552,0)]),((380,155,0,0),[(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,7690598204701052),(4305441243766194,6385694984477228),(2719696793371278,5439393586742556),(-1704910777399050,0)]),((380,166,0,0),[(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,7547960197302973),(4595624380716333,6403506180571523),(0,2719696793371278),(-1919698612555425,0)]),((380,166,1,0),[(4716158501352293,5305678314021329),(127336279536511924,130873398412526144),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(5439393586742556,7616340692317146),(4690223031321206,6458161865649291),(0,2719696793371278),(-2097387595421373,0)]),((380,173,0,0),[(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(0,14148475504056880),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8586637268866447),(0,5439393586742556),(-4305441243766195,0)]),((380,173,2,0),[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(901297827378283,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,173,3,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(1174495548261802,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]),((380,173,4,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(1174271449144344,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0380.rows batchQueries = true := by native_decide
theorem linksP380L149S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L149S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L149S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP380L149S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L149S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L149S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP380L149S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L149S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L149S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP380L149S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L149S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L149S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP380L150S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L150S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L150S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP380L150S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L150S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L150S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP380L150S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L150S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L150S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP380L150S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L150S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L150S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP380L150S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L150S4O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L150S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP380L155S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L155S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L155S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP380L166S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L166S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L166S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP380L166S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L166S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L166S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP380L173S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L173S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L173S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP380L173S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L173S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L173S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP380L173S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L173S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L173S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP380L173S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L173S4O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L173S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0380Block0000
