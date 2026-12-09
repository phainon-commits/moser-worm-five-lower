import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0803
def c27839 : Cut := ⟨27839,[(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f27839 : AnnotatedLeaf := [⟨⟨19574879207119232,[4, 0, 9, 8, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨52482714830808703,[0, 9, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t27839 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (0,1) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done))
def c28371 : Cut := ⟨28371,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]⟩
def f28371 : AnnotatedLeaf := [⟨⟨16451185964339569,[4, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨55606408073588366,[4, 9, 2, 1]⟩,.terminal⟩]
def t28371 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done))))
def c28701 : Cut := ⟨28701,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f28701 : AnnotatedLeaf := [⟨⟨40634969550583543,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31422624487344392,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t28701 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,0) (.branch (1,3) .done .done) .done)) .done))
def c28770 : Cut := ⟨28770,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(0,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f28770 : AnnotatedLeaf := [⟨⟨27497833969267015,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨44559760068660920,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩]
def t28770 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))) .done)
def c28878 : Cut := ⟨28878,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,4843621399236968)]⟩
def f28878 : AnnotatedLeaf := [⟨⟨27245978050412867,[4, 0, 6, 2, 1, 9, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44811615987515068,[2, 7, 12, 1, 9, 10, 11, 0, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩]
def t28878 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done))
def c28983 : Cut := ⟨28983,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f28983 : AnnotatedLeaf := [⟨⟨54319141814196453,[0, 9, 5, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17738452223731482,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t28983 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)))
def c29005 : Cut := ⟨29005,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f29005 : AnnotatedLeaf := [⟨⟨39786976976913163,[0, 2, 10, 1, 3, 7]⟩,.terminal⟩,⟨⟨32270617061014772,[0, 9, 5, 10, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩]
def t29005 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (0,1) (.branch (1,1) (.branch (1,0) .done .done) .done) .done) .done))
def c29098 : Cut := ⟨29098,[(66026219018932111,68384298269608258),(84890853024341283,95502209652383943),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,9518938776799473),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]⟩
def f29098 : AnnotatedLeaf := [⟨⟨29976038094901086,[0, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨42081555943026849,[0, 2, 10, 1, 3, 7]⟩,.terminal⟩]
def t29098 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)))
def cuts : List Cut := [c27839,c28371,c28701,c28770,c28878,c28983,c29005,c29098]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27839,t27839,c27839.box),(f28371,t28371,c28371.box),(f28701,t28701,c28701.box),(f28770,t28770,c28770.box),(f28878,t28878,c28878.box),(f28983,t28983,c28983.box),(f29005,t29005,c29005.box),(f29098,t29098,c29098.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27839 : FifthStrict.CornerKernel.rawCheck f27839 t27839 c27839.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27839 : StrictCut c27839 := physical c27839 f27839 t27839 check27839
theorem check28371 : FifthStrict.CornerKernel.rawCheck f28371 t28371 c28371.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28371 : StrictCut c28371 := physical c28371 f28371 t28371 check28371
theorem check28701 : FifthStrict.CornerKernel.rawCheck f28701 t28701 c28701.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28701 : StrictCut c28701 := physical c28701 f28701 t28701 check28701
theorem check28770 : FifthStrict.CornerKernel.rawCheck f28770 t28770 c28770.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28770 : StrictCut c28770 := physical c28770 f28770 t28770 check28770
theorem check28878 : FifthStrict.CornerKernel.rawCheck f28878 t28878 c28878.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28878 : StrictCut c28878 := physical c28878 f28878 t28878 check28878
theorem check28983 : FifthStrict.CornerKernel.rawCheck f28983 t28983 c28983.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28983 : StrictCut c28983 := physical c28983 f28983 t28983 check28983
theorem check29005 : FifthStrict.CornerKernel.rawCheck f29005 t29005 c29005.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29005 : StrictCut c29005 := physical c29005 f29005 t29005 check29005
theorem check29098 : FifthStrict.CornerKernel.rawCheck f29098 t29098 c29098.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29098 : StrictCut c29098 := physical c29098 f29098 t29098 check29098
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27839
  · exact area28371
  · exact area28701
  · exact area28770
  · exact area28878
  · exact area28983
  · exact area29005
  · exact area29098
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0803
