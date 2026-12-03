import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree09745
def cn0 : Cut := ⟨9745,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-16543094849074194),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9621566624964007),(-2719696793371279,0),(-6092955964666564,-4305441243766195)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨9745,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16543094849074194),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9621566624964007),(-2719696793371279,0),(-6092955964666564,-4305441243766195)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨45154883017244226,[2, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26902711020683709,[2, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨9745,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16543094849074194),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9621566624964007),(-2719696793371279,0),(-6092955964666564,-4305441243766195)]⟩
theorem splitn : WormCoverage.split cn.box 2 (10611356628042660) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (10611356628042660) splitn arean0 arean1
end FifthStrict.CloudFourTree09745
