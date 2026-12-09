import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0847
def c27272 : Cut := ⟨27272,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f27272 : AnnotatedLeaf := [⟨⟨22947628161538762,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27476914452215621,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7644216036099745,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13988835388073806,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27272 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done)) .done) .done)
def c27431 : Cut := ⟨27431,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27431 : AnnotatedLeaf := [⟨⟨17697248250308714,[0, 6, 2, 7, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨13104853851245130,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12395932217895169,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨28859559718478922,[0, 9, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27431 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done))))
def c27432 : Cut := ⟨27432,[(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(1359848396685639,5439393586742556),(-4305441243766195,0)]⟩
def f27432 : AnnotatedLeaf := [⟨⟨8178438780861741,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1628895924411746,[0, 9, 2, 7, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨33745661879647416,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨28504597453007031,[0, 6, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩]
def t27432 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done) .done)
def c27447 : Cut := ⟨27447,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27447 : AnnotatedLeaf := [⟨⟨10289849576716428,[4, 0, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨4010722297444149,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25307954903463222,[5, 6, 10, 1, 11, 7, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32449067260304136,[4, 9, 5, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t27447 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (0,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)) .done)
def c27516 : Cut := ⟨27516,[(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f27516 : AnnotatedLeaf := [⟨⟨11803019419836194,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15239831947921050,[0, 9, 5, 1, 7]⟩,.terminal⟩,⟨⟨15051265871235077,[0, 9, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29963476798935613,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t27516 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (0,1) (.branch (2,3) .done .done) .done) (.branch (0,1) .done .done)))
def c27546 : Cut := ⟨27546,[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(2719696793371278,8159090380113834),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-2152720621883098,0)]⟩
def f27546 : AnnotatedLeaf := [⟨⟨25504710279158721,[0, 2, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8717706870605006,[0, 9, 5, 3, 4]⟩,.terminal⟩,⟨⟨26555025013497605,[0, 9, 2, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11280151874666601,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t27546 : CornerProof.Search := (.branch (0,0) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done))) .done)
def c27612 : Cut := ⟨27612,[(56593902016227524,58951981266903670),(148558992792597245,162707468296654125),(0,7074237752028440),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27612 : AnnotatedLeaf := [⟨⟨19732545310424533,[9, 8, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10569477634664820,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27193088109483910,[0, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14562482983354671,[9, 2, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t27612 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (2,3) .done (.branch (2,0) .done .done)))) .done)
def c27643 : Cut := ⟨27643,[(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]⟩
def f27643 : AnnotatedLeaf := [⟨⟨26673733361262870,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨16208931199278886,[0, 8, 5, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨24583514129444204,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨4591415347941974,[0, 9, 5, 3, 7]⟩,.terminal⟩]
def t27643 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (2,1) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)) .done)
def cuts : List Cut := [c27272,c27431,c27432,c27447,c27516,c27546,c27612,c27643]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27272,t27272,c27272.box),(f27431,t27431,c27431.box),(f27432,t27432,c27432.box),(f27447,t27447,c27447.box),(f27516,t27516,c27516.box),(f27546,t27546,c27546.box),(f27612,t27612,c27612.box),(f27643,t27643,c27643.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27272 : FifthStrict.CornerKernel.rawCheck f27272 t27272 c27272.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27272 : StrictCut c27272 := physical c27272 f27272 t27272 check27272
theorem check27431 : FifthStrict.CornerKernel.rawCheck f27431 t27431 c27431.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27431 : StrictCut c27431 := physical c27431 f27431 t27431 check27431
theorem check27432 : FifthStrict.CornerKernel.rawCheck f27432 t27432 c27432.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27432 : StrictCut c27432 := physical c27432 f27432 t27432 check27432
theorem check27447 : FifthStrict.CornerKernel.rawCheck f27447 t27447 c27447.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27447 : StrictCut c27447 := physical c27447 f27447 t27447 check27447
theorem check27516 : FifthStrict.CornerKernel.rawCheck f27516 t27516 c27516.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27516 : StrictCut c27516 := physical c27516 f27516 t27516 check27516
theorem check27546 : FifthStrict.CornerKernel.rawCheck f27546 t27546 c27546.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27546 : StrictCut c27546 := physical c27546 f27546 t27546 check27546
theorem check27612 : FifthStrict.CornerKernel.rawCheck f27612 t27612 c27612.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27612 : StrictCut c27612 := physical c27612 f27612 t27612 check27612
theorem check27643 : FifthStrict.CornerKernel.rawCheck f27643 t27643 c27643.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27643 : StrictCut c27643 := physical c27643 f27643 t27643 check27643
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27272
  · exact area27431
  · exact area27432
  · exact area27447
  · exact area27516
  · exact area27546
  · exact area27612
  · exact area27643
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0847
