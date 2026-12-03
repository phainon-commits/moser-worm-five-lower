import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15473
def cn0000 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,5305678314021330),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10225422953944712),(0,1359848396685639),(-4305441243766195,-2690900777353872)]⟩
def fn0000 : AnnotatedLeaf := [⟨⟨11401070907906891,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨29126824620288097,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7366874628259984,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨881778288962758,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2453444629466036,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20827600963044166,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def tn0000 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done .done))
theorem checkn0000 : CornerKernel.rawCheck fn0000 tn0000 cn0000.box = true := by decide +kernel
theorem arean0000 : StrictCut cn0000 := physical cn0000 fn0000 tn0000 checkn0000
def cn0001 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,5305678314021330),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-2690900777353872)]⟩
def fn0001 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def tn0001 : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn0001 : CornerKernel.rawCheck fn0001 tn0001 cn0001.box = true := by decide +kernel
theorem arean0001 : StrictCut cn0001 := physical cn0001 fn0001 tn0001 checkn0001
def cn000 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,5305678314021330),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2690900777353872)]⟩
theorem splitn000 : WormCoverage.split cn000.box 7 (1359848396685639) = some (cn0000.box,cn0001.box) := by decide +kernel
theorem arean000 : StrictCut cn000 :=
  CloudFourSplit.join cn000 cn0000 cn0001 7 (1359848396685639) splitn000 arean0000 arean0001
def cn00100 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,2652839157010665),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10225422953944712),(0,1359848396685639),(-2690900777353872,-1076360310941549)]⟩
def fn00100 : AnnotatedLeaf := [⟨⟨11401070907906891,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨29126824620288097,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7366874628259984,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨881778288962758,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2453444629466036,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20827600963044166,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def tn00100 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (0,1) .done .done) .done))
theorem checkn00100 : CornerKernel.rawCheck fn00100 tn00100 cn00100.box = true := by decide +kernel
theorem arean00100 : StrictCut cn00100 := physical cn00100 fn00100 tn00100 checkn00100
def cn00101 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(2652839157010665,5305678314021330),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10225422953944712),(0,1359848396685639),(-2690900777353872,-1076360310941549)]⟩
def fn00101 : AnnotatedLeaf := [⟨⟨11401070907906891,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨29126824620288097,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7366874628259984,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨881778288962758,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2453444629466036,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20827600963044166,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def tn00101 : CornerProof.Search := .done
theorem checkn00101 : CornerKernel.rawCheck fn00101 tn00101 cn00101.box = true := by decide +kernel
theorem arean00101 : StrictCut cn00101 := physical cn00101 fn00101 tn00101 checkn00101
def cn0010 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,5305678314021330),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10225422953944712),(0,1359848396685639),(-2690900777353872,-1076360310941549)]⟩
theorem splitn0010 : WormCoverage.split cn0010.box 2 (2652839157010665) = some (cn00100.box,cn00101.box) := by decide +kernel
theorem arean0010 : StrictCut cn0010 :=
  CloudFourSplit.join cn0010 cn00100 cn00101 2 (2652839157010665) splitn0010 arean00100 arean00101
def cn0011 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,5305678314021330),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10225422953944712),(1359848396685639,2719696793371278),(-2690900777353872,-1076360310941549)]⟩
def fn0011 : AnnotatedLeaf := [⟨⟨13066388012058880,[12, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨52674448847854848,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨6316757178014208,[7, 1, 5, 4, 0, 6, 2]⟩,.terminal⟩]
def tn0011 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))) .done))
theorem checkn0011 : CornerKernel.rawCheck fn0011 tn0011 cn0011.box = true := by decide +kernel
theorem arean0011 : StrictCut cn0011 := physical cn0011 fn0011 tn0011 checkn0011
def cn001 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,5305678314021330),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10225422953944712),(0,2719696793371278),(-2690900777353872,-1076360310941549)]⟩
theorem splitn001 : WormCoverage.split cn001.box 7 (1359848396685639) = some (cn0010.box,cn0011.box) := by decide +kernel
theorem arean001 : StrictCut cn001 :=
  CloudFourSplit.join cn001 cn0010 cn0011 7 (1359848396685639) splitn001 arean0010 arean0011
def cn00 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,5305678314021330),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10225422953944712),(0,2719696793371278),(-4305441243766195,-1076360310941549)]⟩
theorem splitn00 : WormCoverage.split cn00.box 8 (-2690900777353872) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 8 (-2690900777353872) splitn00 arean000 arean001
def cn01 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,5305678314021330),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-10225422953944712,-8610882487532389),(0,2719696793371278),(-4305441243766195,-1076360310941549)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨62524516274119936,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨9533077763808000,[7, 1, 5, 4, 0, 6, 2]⟩,.terminal⟩]
def tn01 : CornerProof.Search := (.branch (1,1) .done .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,5305678314021330),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-8610882487532389),(0,2719696793371278),(-4305441243766195,-1076360310941549)]⟩
theorem splitn0 : WormCoverage.split cn0.box 6 (-10225422953944712) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 6 (-10225422953944712) splitn0 arean00 arean01
def cn100 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,10611356628042660),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2690900777353872)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨11401070907906891,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨29126824620288097,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7366874628259984,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨881778288962758,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2453444629466036,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨20827600963044166,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def tn100 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done (.branch (2,3) .done (.branch (2,0) .done .done))))
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,10611356628042660),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10225422953944712),(0,2719696793371278),(-2690900777353872,-1076360310941549)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨11401070907906891,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨29126824620288097,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7366874628259984,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨881778288962758,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2453444629466036,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20827600963044166,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def tn101 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done (.branch (0,0) .done (.branch (2,0) .done .done))))
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,10611356628042660),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10225422953944712),(0,2719696793371278),(-4305441243766195,-1076360310941549)]⟩
theorem splitn10 : WormCoverage.split cn10.box 8 (-2690900777353872) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 8 (-2690900777353872) splitn10 arean100 arean101
def cn11 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,10611356628042660),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-10225422953944712,-8610882487532389),(0,2719696793371278),(-4305441243766195,-1076360310941549)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨62524516274119936,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨9533077763808000,[7, 1, 5, 4, 0, 6, 2]⟩,.terminal⟩]
def tn11 : CornerProof.Search := (.branch (1,1) .done .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,10611356628042660),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-8610882487532389),(0,2719696793371278),(-4305441243766195,-1076360310941549)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (-10225422953944712) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (-10225422953944712) splitn1 arean10 arean11
def cn : Cut := ⟨15473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,10611356628042660),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-8610882487532389),(0,2719696793371278),(-4305441243766195,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 2 (5305678314021330) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (5305678314021330) splitn arean0 arean1
end FifthStrict.CloudFourTree15473
