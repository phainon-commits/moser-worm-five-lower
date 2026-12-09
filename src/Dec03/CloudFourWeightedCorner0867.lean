import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0867
def c17450 : Cut := ⟨17450,[(60131020892241743,61310060517579817),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-4079545190056918,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f17450 : AnnotatedLeaf := [⟨⟨10361979084233206,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27376598292277300,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10132518233260482,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5932968001833626,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18253530426323320,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t17450 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) (.branch (2,0) (.branch (2,1) .done .done) .done) (.branch (2,0) .done .done)))
def c17542 : Cut := ⟨17542,[(66026219018932111,70742377520284405),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17542 : AnnotatedLeaf := [⟨⟨3565501266141102,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1790897248479697,[0, 6, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1443772615453718,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12126865919165814,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨53130556988687603,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t17542 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done))
def c18077 : Cut := ⟨18077,[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-5313062933451201),(0,5439393586742556),(-1076360310941549,0)]⟩
def f18077 : AnnotatedLeaf := [⟨⟨7756338069367771,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14452063799858814,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23278481278913739,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨22927081541242483,[0, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3643629348545126,[0, 2, 10, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t18077 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,0) (.branch (0,1) (.branch (2,1) .done .done) .done) .done)) .done)
def c18235 : Cut := ⟨18235,[(64847179393594037,66026219018932111),(209574293403842542,212227132560853208),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,10198862975142293),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f18235 : AnnotatedLeaf := [⟨⟨13794551094966524,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨12873563818247753,[0, 9, 7, 8, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨16283936397467461,[2, 10, 3, 6, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨1445429507771026,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨27660113219475170,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t18235 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done))
def c18357 : Cut := ⟨18357,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f18357 : AnnotatedLeaf := [⟨⟨12147618782331495,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨12095771469975608,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12463194943047430,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23505431354852855,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11845577487720545,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18357 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (1,0) .done (.branch (1,3) (.branch (1,1) .done .done) .done)) .done) .done)
def c18404 : Cut := ⟨18404,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f18404 : AnnotatedLeaf := [⟨⟨6633368182803624,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2997725474529607,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31991019432792605,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6357927236684669,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨24077553711117428,[0, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t18404 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (0,1) (.branch (1,3) .done (.branch (2,0) .done .done)) .done) .done))
def c18496 : Cut := ⟨18496,[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18496 : AnnotatedLeaf := [⟨⟨12465112636725869,[0, 9, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6312728678433616,[0, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4251639517487008,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29416673468545399,[0, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19611439736736041,[0, 9, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t18496 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (1,3) .done (.branch (0,0) .done (.branch (0,3) .done .done))) .done) .done)
def c18507 : Cut := ⟨18507,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1115629537964398),(0,2719696793371278),(-4305441243766195,0)]⟩
def f18507 : AnnotatedLeaf := [⟨⟨20541290129426342,[0, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4467955613435738,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23749575309460950,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨713144712050597,[0, 9, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22585628273554307,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t18507 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,1) (.branch (0,1) (.branch (2,1) .done .done) .done) .done)) .done)
def cuts : List Cut := [c17450,c17542,c18077,c18235,c18357,c18404,c18496,c18507]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17450,t17450,c17450.box),(f17542,t17542,c17542.box),(f18077,t18077,c18077.box),(f18235,t18235,c18235.box),(f18357,t18357,c18357.box),(f18404,t18404,c18404.box),(f18496,t18496,c18496.box),(f18507,t18507,c18507.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17450 : FifthStrict.CornerKernel.rawCheck f17450 t17450 c17450.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17450 : StrictCut c17450 := physical c17450 f17450 t17450 check17450
theorem check17542 : FifthStrict.CornerKernel.rawCheck f17542 t17542 c17542.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17542 : StrictCut c17542 := physical c17542 f17542 t17542 check17542
theorem check18077 : FifthStrict.CornerKernel.rawCheck f18077 t18077 c18077.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18077 : StrictCut c18077 := physical c18077 f18077 t18077 check18077
theorem check18235 : FifthStrict.CornerKernel.rawCheck f18235 t18235 c18235.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18235 : StrictCut c18235 := physical c18235 f18235 t18235 check18235
theorem check18357 : FifthStrict.CornerKernel.rawCheck f18357 t18357 c18357.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18357 : StrictCut c18357 := physical c18357 f18357 t18357 check18357
theorem check18404 : FifthStrict.CornerKernel.rawCheck f18404 t18404 c18404.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18404 : StrictCut c18404 := physical c18404 f18404 t18404 check18404
theorem check18496 : FifthStrict.CornerKernel.rawCheck f18496 t18496 c18496.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18496 : StrictCut c18496 := physical c18496 f18496 t18496 check18496
theorem check18507 : FifthStrict.CornerKernel.rawCheck f18507 t18507 c18507.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18507 : StrictCut c18507 := physical c18507 f18507 t18507 check18507
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17450
  · exact area17542
  · exact area18077
  · exact area18235
  · exact area18357
  · exact area18404
  · exact area18496
  · exact area18507
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0867
