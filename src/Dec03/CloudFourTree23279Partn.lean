import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23279
def cn000 : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨27025527842976849,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20328570368850140,[0, 9, 7, 1, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13064019268349246,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5192431990130584,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4503320059061744,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1943724508559373,[0, 9, 7, 1, 5, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 3 (2719696793371278) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 3 (2719696793371278) splitn00 arean000 arean001
def cn010 : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨20301098634116595,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19903458130938528,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11458559333196064,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9310687839074388,[0, 9, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6571915673042046,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4511874427560315,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := .done
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨48834311279730344,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10681164296771400,[0, 9, 6, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6253240543775159,[0, 9, 6, 7, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3016881607479080,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2297006846975744,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨974989463196209,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn011 : CornerProof.Search := .done
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 3 (2719696793371278) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 3 (2719696793371278) splitn01 arean010 arean011
def cn0 : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (-2719696793371279) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (-2719696793371279) splitn0 arean00 arean01
def cn10 : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[7, 1, 11, 5, 4, 0, 9]⟩,.terminal⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn110 : CornerProof.Search := .done
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨22542849942191329,[0, 9, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18008789696528584,[0, 9, 6, 7, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12641029821004702,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11269678761439844,[0, 9, 6, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3807439335859469,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3787806480904008,[0, 9, 6, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn11 : WormCoverage.split cn11.box 3 (2719696793371278) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 3 (2719696793371278) splitn11 arean110 arean111
def cn1 : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 7 (-2719696793371279) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 7 (-2719696793371279) splitn1 arean10 arean11
def cn : Cut := ⟨23279,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree23279
