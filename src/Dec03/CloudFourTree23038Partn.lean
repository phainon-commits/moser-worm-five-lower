import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23038
def cn0 : Cut := ⟨23038,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨18414521861392128,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨24648928248978944,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨20910167101634816,[9, 2, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨8083976825922048,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨23038,[(58951981266903670,61310060517579817),(328952055469322472,330720614907329582),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨39008816201794560,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨20388546715579392,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨728331765597440,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6925596488871168,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨5006302866085376,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨23038,[(58951981266903670,61310060517579817),(330720614907329582,331604894626333137),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨39008816201794560,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨20388546715579392,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨728331765597440,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6925596488871168,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨5006302866085376,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def tn110 : CornerProof.Search := .done
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨23038,[(58951981266903670,61310060517579817),(331604894626333137,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨25377109497430498,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17426356361336078,[0, 9, 2, 1, 3, 4, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9119148995189084,[0, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7812331140063277,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 4 8 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4323230441576994,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4323092543225644,[0, 2, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3676325059106361,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨23038,[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn11 : WormCoverage.split cn11.box 1 (331604894626333137) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 1 (331604894626333137) splitn11 arean110 arean111
def cn1 : Cut := ⟨23038,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 1 (330720614907329582) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 1 (330720614907329582) splitn1 arean10 arean11
def cn : Cut := ⟨23038,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree23038
