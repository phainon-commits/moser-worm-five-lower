import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0046
def c11014 : Cut := ⟨11014,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f11014 : AnnotatedLeaf := [⟨⟨35168178116488876,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨5965295422384939,[0, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30924120499054120,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t11014 : CornerProof.Search := (.branch (2,3) .done .done)
def c11092 : Cut := ⟨11092,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11092 : AnnotatedLeaf := [⟨⟨14597566240589586,[9, 5, 6, 1, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21040517318155272,[0, 5, 2, 6, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨36419510479183077,[9, 5, 2, 1, 7, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t11092 : CornerProof.Search := (.branch (2,0) .done .done)
def c11251 : Cut := ⟨11251,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f11251 : AnnotatedLeaf := [⟨⟨17811804836849459,[9, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17286554191649692,[9, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36959235009428783,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t11251 : CornerProof.Search := (.branch (1,0) .done .done)
def c11295 : Cut := ⟨11295,[(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f11295 : AnnotatedLeaf := [⟨⟨35051970583242949,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10886273453102495,[2, 7, 10, 11, 4, 12, 0]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨26119350001582490,[2, 7, 10, 11, 5, 0, 9]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t11295 : CornerProof.Search := (.branch (2,0) .done .done)
def c11338 : Cut := ⟨11338,[(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11338 : AnnotatedLeaf := [⟨⟨11453701209532512,[2, 1, 3, 5, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38574940070675947,[2, 7, 10, 1, 3, 5, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22028952757719476,[0, 9, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11338 : CornerProof.Search := (.branch (2,1) .done .done)
def c11341 : Cut := ⟨11341,[(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f11341 : AnnotatedLeaf := [⟨⟨16310228772380020,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29578926532430244,[2, 7, 1, 3, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨26168438733117670,[0, 9, 6, 2, 10, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t11341 : CornerProof.Search := (.branch (0,0) .done .done)
def c11353 : Cut := ⟨11353,[(62489100142917890,63668139768255964),(314803579965265592,316572139403272702),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f11353 : AnnotatedLeaf := [⟨⟨28822580193564221,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17061527404726092,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨26173486439637621,[0, 9, 6, 7, 10, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def t11353 : CornerProof.Search := (.branch (1,0) .done .done)
def c11397 : Cut := ⟨11397,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-752664628156249),(0,5439393586742556),(-4305441243766195,0)]⟩
def f11397 : AnnotatedLeaf := [⟨⟨21068300513671399,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7414355834296647,[0, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43574937689959889,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t11397 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c11014,c11092,c11251,c11295,c11338,c11341,c11353,c11397]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11014,t11014,c11014.box),(f11092,t11092,c11092.box),(f11251,t11251,c11251.box),(f11295,t11295,c11295.box),(f11338,t11338,c11338.box),(f11341,t11341,c11341.box),(f11353,t11353,c11353.box),(f11397,t11397,c11397.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11014 : FifthStrict.CornerKernel.rawCheck f11014 t11014 c11014.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11014 : StrictCut c11014 := physical c11014 f11014 t11014 check11014
theorem check11092 : FifthStrict.CornerKernel.rawCheck f11092 t11092 c11092.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11092 : StrictCut c11092 := physical c11092 f11092 t11092 check11092
theorem check11251 : FifthStrict.CornerKernel.rawCheck f11251 t11251 c11251.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11251 : StrictCut c11251 := physical c11251 f11251 t11251 check11251
theorem check11295 : FifthStrict.CornerKernel.rawCheck f11295 t11295 c11295.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11295 : StrictCut c11295 := physical c11295 f11295 t11295 check11295
theorem check11338 : FifthStrict.CornerKernel.rawCheck f11338 t11338 c11338.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11338 : StrictCut c11338 := physical c11338 f11338 t11338 check11338
theorem check11341 : FifthStrict.CornerKernel.rawCheck f11341 t11341 c11341.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11341 : StrictCut c11341 := physical c11341 f11341 t11341 check11341
theorem check11353 : FifthStrict.CornerKernel.rawCheck f11353 t11353 c11353.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11353 : StrictCut c11353 := physical c11353 f11353 t11353 check11353
theorem check11397 : FifthStrict.CornerKernel.rawCheck f11397 t11397 c11397.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11397 : StrictCut c11397 := physical c11397 f11397 t11397 check11397
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11014
  · exact area11092
  · exact area11251
  · exact area11295
  · exact area11338
  · exact area11341
  · exact area11353
  · exact area11397
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0046
