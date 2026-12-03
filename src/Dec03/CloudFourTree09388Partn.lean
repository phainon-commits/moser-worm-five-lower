import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree09388
def cn00 : Cut := ⟨9388,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨5858209761228750,[4, 0, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨833610598476349,[4, 9, 6, 2, 7, 1, 3]⟩,(.rotate 4 .terminal)⟩,⟨⟨3359532055515871,[0, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22992066200949512,[4, 9, 6, 2, 7, 1, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨15040284582134073,[4, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23973890839623377,[0, 6, 2, 7, 10, 1, 8, 3, 5, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨9388,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨5858209761228750,[4, 0, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨833610598476349,[4, 9, 6, 2, 7, 1, 3]⟩,(.rotate 5 .terminal)⟩,⟨⟨3359532055515871,[0, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22992066200949512,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15040284582134073,[4, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23973890839623377,[0, 6, 2, 7, 10, 1, 8, 3, 5, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨9388,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (-2719696793371279) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (-2719696793371279) splitn0 arean00 arean01
def cn1 : Cut := ⟨9388,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨5858209761228750,[4, 0, 6, 2, 7, 1, 11, 3]⟩,(.rotate 4 .terminal)⟩,⟨⟨833610598476349,[4, 9, 6, 2, 7, 1, 3]⟩,(.rotate 4 .terminal)⟩,⟨⟨3359532055515871,[0, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22992066200949512,[4, 9, 6, 2, 7, 1, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨15040284582134073,[4, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨23973890839623377,[0, 6, 2, 7, 10, 1, 8, 3, 5, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨9388,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree09388
