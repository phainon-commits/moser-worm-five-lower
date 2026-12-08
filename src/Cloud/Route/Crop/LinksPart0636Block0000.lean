import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0636Block0000
import Cloud.Route.Crop.Target0636
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0636Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((636,78,0,0),[(4716158501352293,7074237752028440),(247598321320995409,254672559073023850),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(0,5439393586742556),(4416915782894749,8222285970949009),(0,5439393586742556),(-3903137211068980,0)]),((636,78,1,0),[(4716158501352293,7074237752028440),(247598321320995409,254672559073023850),(0,7074237752028440),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(0,5439393586742556),(4363779792475241,8610882487532388),(0,5439393586742556),(-3625435890558090,0)]),((636,124,0,0),[(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(0,5439393586742556),(-3670133936715757,0)]),((636,124,1,0),[(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(8159090380113834,10424620408055040),(6691968582176036,8610882487532388),(0,5439393586742556),(-3026911102960253,0)]),((636,124,2,0),[(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(5439393586742556,8159090380113834),(6496785456629561,8610882487532388),(0,5439393586742556),(-3885075254547433,0)]),((636,124,3,0),[(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(5439393586742556,8159090380113834),(6415946203606230,8610882487532388),(0,5439393586742556),(-3903744656586719,0)]),((636,124,4,0),[(2358079250676146,4716158501352293),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(5534518978359846,8610882487532388),(0,5439393586742556),(-4006200467245488,0)]),((636,376,0,0),[(4716158501352293,7074237752028440),(254672559073023850,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4671849065417475,8610882487532388),(0,5439393586742556),(-538180155470775,0)]),((636,376,1,0),[(4716158501352293,7074237752028440),(254672559073023850,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4835479611686622,8610882487532388),(0,5439393586742556),(-538180155470775,0)]),((636,376,2,0),[(4716158501352293,9432317002704587),(261746796825052290,268821034577080730),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4963976316254757,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]),((636,438,0,0),[(4716158501352293,7074237752028440),(254672559073023850,261746796825052290),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5569250018110187,8610882487532388),(0,2719696793371278),(-538180155470775,0)]),((636,438,1,0),[(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,10922589543748889),(0,2719696793371278),(-2152720621883098,0)]),((636,438,2,0),[(4716158501352293,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,10810405237319061),(0,2719696793371278),(-2152720621883098,0)]),((636,674,0,0),[(0,2358079250676146),(247598321320995409,254672559073023850),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,6328716883143618),(5439393586742556,10878787173485113),(5321036106231498,8610882487532388),(5439393586742556,6799241983428195),(-1076360310941549,0)]),((636,674,2,0),[(0,4716158501352293),(240524083568966969,254672559073023850),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,7778203665804543),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((636,677,0,0),[(0,1179039625338073),(254672559073023850,261746796825052290),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8496905388162896),(10878787173485113,13598483966856391),(8610882487532388,11589851511451387),(5439393586742556,5779355685913965),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0636.rows batchQueries = true := by native_decide
theorem linksP636L78S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L78S0O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L78S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP636L78S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L78S1O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L78S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP636L124S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L124S0O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L124S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP636L124S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L124S1O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L124S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP636L124S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L124S2O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L124S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP636L124S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L124S3O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L124S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP636L124S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L124S4O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L124S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP636L376S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L376S0O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L376S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP636L376S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L376S1O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L376S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP636L376S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L376S2O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L376S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP636L438S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L438S0O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L438S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP636L438S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L438S1O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L438S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP636L438S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L438S2O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L438S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP636L674S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L674S0O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L674S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP636L674S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L674S2O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L674S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP636L677S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P636L677S0O0.localLedger k = some b → Target0636.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P636L677S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0636Block0000
