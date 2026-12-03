import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35472
def cn0 : Cut := ⟨35472,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-7880703431595675,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨5680723620490020,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨1618421416369611,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨2001211532025415,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨35674439604936431,[0, 8, 5, 1, 7, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15699633833377672,[0, 2, 1, 3, 7, 4]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11383164030728784,[0, 2, 1, 7, 4]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (0,2) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨35472,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-7880703431595675,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨938504334652707,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1363033163561163,[0, 9, 5, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1682497840916802,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨30149410858033573,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18767812987729605,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19156334853034083,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨35472,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-7880703431595675,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨5397906493634907,[0, 8, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨783618912446661,[0, 8, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨55396893718054763,[0, 8, 5, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨262552796368931,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10216622117422672,[0, 8, 5, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨35472,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-7880703431595675,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 7 (2719696793371278) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 7 (2719696793371278) splitn1 arean10 arean11
def cn : Cut := ⟨35472,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-7880703431595675,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (8159090380113834) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (8159090380113834) splitn arean0 arean1
end FifthStrict.CloudFourTree35472
