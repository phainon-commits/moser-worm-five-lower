import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0192
def c1417 : Cut := ⟨1417,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-2719696793371279,-2379734694199870),(-1076360310941549,0)]⟩
def f1417 : AnnotatedLeaf := [⟨⟨18203317140734976,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨15691512640195328,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14103441443009792,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12108723954765312,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11950598859222528,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩]
def t1417 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done) .done)
def c1423 : Cut := ⟨1423,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-6458161865649292,-4305441243766195),(-12238635570170754,-11898673470999344),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f1423 : AnnotatedLeaf := [⟨⟨38288336704719104,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2212291375205120,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨14174019638071808,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨4214808917808384,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13168137402123520,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1423 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) (.branch (0,3) .done .done) .done))) .done)
def c2011 : Cut := ⟨2011,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9482526453236243),(-1359848396685640,0),(-3685200459053147,-2152720621883098)]⟩
def f2011 : AnnotatedLeaf := [⟨⟨34571691551297792,[6, 2, 7, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16641601652840448,[2, 7, 1, 11, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8535690898952192,[6, 2, 7, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3869549185760768,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8439060749076736,[6, 2, 7, 1, 12, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t2011 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done (.branch (1,0) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)))
def c2244 : Cut := ⟨2244,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7399977137723148,-7265432098855454),(-1359848396685640,-679924198342820),(-8879972565267777,-8610882487532389),(0,679924198342819),(-3229080932824647,-2152720621883098)]⟩
def f2244 : AnnotatedLeaf := [⟨⟨2852431052824320,[6, 2, 7, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨24170748821786880,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨14148595103253760,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24802848439385088,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6082970620677888,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t2244 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done))
def c9352 : Cut := ⟨9352,[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-8141015092937391,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2246843692367319)]⟩
def f9352 : AnnotatedLeaf := [⟨⟨21617361873517056,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17663734742114048,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨14689307784117760,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨2720385520605184,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨15366804117573888,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩]
def t9352 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)))
def c17358 : Cut := ⟨17358,[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]⟩
def f17358 : AnnotatedLeaf := [⟨⟨39011773810791936,[10, 11, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨21204994604004352,[8, 10, 1, 6, 12, 0]⟩,.terminal⟩,⟨⟨5241091740134912,[0, 8, 10, 3, 6]⟩,.terminal⟩,⟨⟨4029645808673792,[10, 1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨2570088074322944,[0, 2, 8, 1, 6]⟩,.terminal⟩]
def t17358 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done))
def c28001 : Cut := ⟨28001,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f28001 : AnnotatedLeaf := [⟨⟨26800824619554816,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨6257326561424896,[12, 0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨5917141620804352,[12, 0, 9, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨22307957228509184,[4, 12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10774344007634688,[12, 0, 9, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t28001 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (0,0) .done .done)))))
def c29403 : Cut := ⟨29403,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]⟩
def f29403 : AnnotatedLeaf := [⟨⟨17439911169419520,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨2901298437682176,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨8166189115891712,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨10715028123886592,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨32835167191047936,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩]
def t29403 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done))))
def cuts : List Cut := [c1417,c1423,c2011,c2244,c9352,c17358,c28001,c29403]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1417,t1417,c1417.box),(f1423,t1423,c1423.box),(f2011,t2011,c2011.box),(f2244,t2244,c2244.box),(f9352,t9352,c9352.box),(f17358,t17358,c17358.box),(f28001,t28001,c28001.box),(f29403,t29403,c29403.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1417 : FifthStrict.CornerKernel.rawCheck f1417 t1417 c1417.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1417 : StrictCut c1417 := physical c1417 f1417 t1417 check1417
theorem check1423 : FifthStrict.CornerKernel.rawCheck f1423 t1423 c1423.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1423 : StrictCut c1423 := physical c1423 f1423 t1423 check1423
theorem check2011 : FifthStrict.CornerKernel.rawCheck f2011 t2011 c2011.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2011 : StrictCut c2011 := physical c2011 f2011 t2011 check2011
theorem check2244 : FifthStrict.CornerKernel.rawCheck f2244 t2244 c2244.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2244 : StrictCut c2244 := physical c2244 f2244 t2244 check2244
theorem check9352 : FifthStrict.CornerKernel.rawCheck f9352 t9352 c9352.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9352 : StrictCut c9352 := physical c9352 f9352 t9352 check9352
theorem check17358 : FifthStrict.CornerKernel.rawCheck f17358 t17358 c17358.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17358 : StrictCut c17358 := physical c17358 f17358 t17358 check17358
theorem check28001 : FifthStrict.CornerKernel.rawCheck f28001 t28001 c28001.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28001 : StrictCut c28001 := physical c28001 f28001 t28001 check28001
theorem check29403 : FifthStrict.CornerKernel.rawCheck f29403 t29403 c29403.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29403 : StrictCut c29403 := physical c29403 f29403 t29403 check29403
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1417
  · exact area1423
  · exact area2011
  · exact area2244
  · exact area9352
  · exact area17358
  · exact area28001
  · exact area29403
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0192
