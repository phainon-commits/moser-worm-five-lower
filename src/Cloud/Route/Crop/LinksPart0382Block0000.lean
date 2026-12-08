import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0000
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,73,1,0),[(8253277377366513,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,3399620991714097),(3498171010560032,3767261088295419),(0,2719696793371278),(4305441243766194,6304746203910961),(0,2719696793371278),(0,2152720621883097)]),((382,73,2,0),[(7074237752028440,8253277377366513),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,3399620991714097),(3498171010560032,3767261088295419),(0,2719696793371278),(4305441243766194,6442883493985430),(0,2719696793371278),(0,2152720621883097)]),((382,73,4,0),[(8253277377366513,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,3399620991714097),(3498171010560032,3767261088295419),(0,2719696793371278),(4305441243766194,6399140931524706),(0,2719696793371278),(0,2152720621883097)]),((382,74,0,0),[(8253277377366513,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,4079545190056917),(4170896204898500,4305441243766194),(0,1359848396685639),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(623052472032407,2152720621883097)]),((382,85,3,0),[(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4163191626799981)]),((382,123,0,0),[(4716158501352293,5305678314021329),(120262041784483484,123799160660497704),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4639039801700125,6458161865649291),(0,2719696793371278),(0,2152720621883097)]),((382,128,0,0),[(5305678314021329,5895198126690366),(130873398412526144,134410517288540364),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5341424802464530,6458161865649291),(0,2719696793371278),(0,2152720621883097)]),((382,128,1,0),[(4716158501352293,5305678314021329),(130873398412526144,134410517288540364),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5452116796121833,6458161865649291),(0,2719696793371278),(0,2152720621883097)]),((382,128,2,0),[(5305678314021329,5895198126690366),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5253761695285808,6458161865649291),(0,2719696793371278),(0,2152720621883097)]),((382,128,3,0),[(4716158501352293,5305678314021329),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5365672903434233,6458161865649291),(0,2719696793371278),(0,2152720621883097)]),((382,128,4,0),[(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4702794199177063,6458161865649291),(0,2719696793371278),(0,2152720621883097)]),((382,128,5,0),[(4716158501352293,5305678314021329),(127336279536511924,130873398412526144),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4815195398964946,6458161865649291),(0,2719696793371278),(0,2152720621883097)]),((382,128,6,0),[(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]),((382,128,7,0),[(4716158501352293,5305678314021329),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4729309232055199,6458161865649291),(0,2719696793371278),(0,2152720621883097)]),((382,129,0,0),[(5895198126690366,7074237752028440),(130873398412526144,134410517288540364),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5125946655557271,6458161865649291),(0,2719696793371278),(0,2152720621883097)]),((382,129,1,0),[(5895198126690366,7074237752028440),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5079383038289962,6458161865649291),(0,2719696793371278),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L73S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L73S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L73S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L73S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L73S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L73S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L73S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L73S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L73S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L74S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L74S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L74S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L85S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L85S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L85S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L123S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L123S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L123S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L128S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L128S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L128S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L128S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L128S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L128S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L128S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L128S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L128S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L128S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L128S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L128S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L128S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L128S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L128S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L128S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L128S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L128S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L128S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L128S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L128S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L128S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L128S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L128S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L129S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L129S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L129S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP382L129S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L129S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L129S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0000
