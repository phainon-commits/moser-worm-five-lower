import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0917
def c6736 : Cut := ⟨6736,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6736 : AnnotatedLeaf := [⟨⟨40013065532484913,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20221769484180890,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11822759021262132,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6736 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (2,1) (.branch (0,3) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done) .done))
def c7697 : Cut := ⟨7697,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f7697 : AnnotatedLeaf := [⟨⟨22014303232678783,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17260422865459808,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32782867939789344,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7697 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,3) (.branch (2,0) .done .done) .done) .done))) .done)
def c8550 : Cut := ⟨8550,[(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8550 : AnnotatedLeaf := [⟨⟨9994976499200736,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨20709075681224195,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨41353541857503004,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8550 : CornerProof.Search := (.branch (2,3) (.branch (1,3) (.branch (2,1) (.branch (0,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done) .done) .done)
def c8739 : Cut := ⟨8739,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f8739 : AnnotatedLeaf := [⟨⟨21991413273241506,[0, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4539868232062418,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨45526312532624010,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t8739 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,1) (.branch (2,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done) .done) .done))
def c8929 : Cut := ⟨8929,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8929 : AnnotatedLeaf := [⟨⟨42382294941042792,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7647985649430029,[6, 2, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22027313447455113,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩]
def t8929 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (1,1) .done (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) .done .done)))) .done) .done)
def c8963 : Cut := ⟨8963,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-17668522058099)]⟩
def f8963 : AnnotatedLeaf := [⟨⟨4600071054844414,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12598438484666125,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨54859084498417395,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8963 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (0,1) (.branch (0,3) .done (.branch (2,1) .done .done)) .done) .done)))
def c9426 : Cut := ⟨9426,[(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f9426 : AnnotatedLeaf := [⟨⟨31127145261347652,[9, 2, 6, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13796975616833118,[9, 2, 6, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27133473159747164,[8, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t9426 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) (.branch (0,3) (.branch (2,1) .done .done) .done) .done))))
def c10139 : Cut := ⟨10139,[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f10139 : AnnotatedLeaf := [⟨⟨39922883435933813,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18731245109081830,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13403465492912292,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t10139 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) (.branch (1,0) .done .done))))
def cuts : List Cut := [c6736,c7697,c8550,c8739,c8929,c8963,c9426,c10139]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6736,t6736,c6736.box),(f7697,t7697,c7697.box),(f8550,t8550,c8550.box),(f8739,t8739,c8739.box),(f8929,t8929,c8929.box),(f8963,t8963,c8963.box),(f9426,t9426,c9426.box),(f10139,t10139,c10139.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6736 : FifthStrict.CornerKernel.rawCheck f6736 t6736 c6736.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6736 : StrictCut c6736 := physical c6736 f6736 t6736 check6736
theorem check7697 : FifthStrict.CornerKernel.rawCheck f7697 t7697 c7697.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7697 : StrictCut c7697 := physical c7697 f7697 t7697 check7697
theorem check8550 : FifthStrict.CornerKernel.rawCheck f8550 t8550 c8550.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8550 : StrictCut c8550 := physical c8550 f8550 t8550 check8550
theorem check8739 : FifthStrict.CornerKernel.rawCheck f8739 t8739 c8739.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8739 : StrictCut c8739 := physical c8739 f8739 t8739 check8739
theorem check8929 : FifthStrict.CornerKernel.rawCheck f8929 t8929 c8929.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8929 : StrictCut c8929 := physical c8929 f8929 t8929 check8929
theorem check8963 : FifthStrict.CornerKernel.rawCheck f8963 t8963 c8963.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8963 : StrictCut c8963 := physical c8963 f8963 t8963 check8963
theorem check9426 : FifthStrict.CornerKernel.rawCheck f9426 t9426 c9426.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9426 : StrictCut c9426 := physical c9426 f9426 t9426 check9426
theorem check10139 : FifthStrict.CornerKernel.rawCheck f10139 t10139 c10139.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10139 : StrictCut c10139 := physical c10139 f10139 t10139 check10139
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6736
  · exact area7697
  · exact area8550
  · exact area8739
  · exact area8929
  · exact area8963
  · exact area9426
  · exact area10139
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0917
