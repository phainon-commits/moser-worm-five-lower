import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15200
def cn00 : Cut := ⟨15200,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨6275343967354911,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨6043468106118006,[6, 2, 7, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨1272466206037274,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4244807156283881,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2139160463549069,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨41694122724241617,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4005119170989353,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨6383106243353821,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (0,0) .done (.branch (1,0) .done .done)) (.branch (1,0) .done .done)) .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨15200,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨5087560494349357,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2640029268884598,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33472406368573478,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30857597906120501,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨15200,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
theorem splitn0 : WormCoverage.split cn0.box 0 (73100456770960552) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 0 (73100456770960552) splitn0 arean00 arean01
def cn1 : Cut := ⟨15200,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨3157753573602451,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8726803997746204,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨2650981809656563,[6, 2, 7, 10, 1, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨12816734888950536,[6, 2, 7, 1, 11, 3, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨787315324476553,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨43918004443495626,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15200,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 2 (5305678314021330) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (5305678314021330) splitn arean0 arean1
end FifthStrict.CloudFourTree15200
