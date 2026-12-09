import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0955
def c25858 : Cut := ⟨25858,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f25858 : AnnotatedLeaf := [⟨⟨21818661294612406,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28736963709491995,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨14242788731143586,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1773898139696311,[2, 7, 10, 1, 5, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨5485282162983636,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t25858 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))) .done)
def c25964 : Cut := ⟨25964,[(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,6458161865649291)]⟩
def f25964 : AnnotatedLeaf := [⟨⟨10774033291263254,[8, 0, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15817319649237383,[0, 2, 6, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2782829258971245,[0, 2, 6, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13507665083839113,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29175746754616940,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t25964 : CornerProof.Search := (.branch (0,3) (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done (.branch (2,2) (.branch (0,1) .done .done) .done))) .done) .done)
def c26361 : Cut := ⟨26361,[(0,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
def f26361 : AnnotatedLeaf := [⟨⟨16198068405269480,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨205127361959213,[0, 9, 5, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26598738320618863,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13567075948679779,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15488584001400598,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t26361 : CornerProof.Search := (.branch (0,3) (.branch (0,0) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,2) (.branch (1,1) .done .done) .done) .done))) .done)
def c26473 : Cut := ⟨26473,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f26473 : AnnotatedLeaf := [⟨⟨17580487638139130,[8, 1, 3, 4, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7680037731949228,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5880970593457511,[2, 10, 1, 3, 6, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨30079938011801969,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10836160062580096,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.rotate 7 .terminal)⟩]
def t26473 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done)) .done)
def c26495 : Cut := ⟨26495,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(13992684042240130,15069044353181679),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f26495 : AnnotatedLeaf := [⟨⟨17865188255181706,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20774888094869561,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4872291093419735,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20270238067791542,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8274988526665390,[0, 1, 11, 6, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def t26495 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) (.branch (2,0) (.branch (2,3) (.branch (1,3) .done (.branch (0,3) .done .done)) .done) .done) .done))
def c26498 : Cut := ⟨26498,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-5381801554707744),(6119317785085375,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f26498 : AnnotatedLeaf := [⟨⟨24459090336388298,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21479728601561156,[0, 9, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8523439291607230,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2795331539754699,[0, 9, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14800004268616550,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t26498 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (0,0) (.branch (2,3) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done) .done) .done)
def c26556 : Cut := ⟨26556,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26556 : AnnotatedLeaf := [⟨⟨20833839874478759,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9682904066621725,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨672931603316589,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10201511650169541,[9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30666406843341320,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t26556 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (2,3) .done .done))))) .done)
def c26723 : Cut := ⟨26723,[(16506554754733027,18864634005409174),(318340698841279812,339563412097365133),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f26723 : AnnotatedLeaf := [⟨⟨4316087181140632,[4, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14392258403552259,[4, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨21657020878451080,[5, 9, 2, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7558205065351114,[5, 9, 2, 10, 1, 11]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24134022509432848,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t26723 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) (.branch (2,3) .done (.branch (1,3) .done (.branch (0,0) .done .done))))
def cuts : List Cut := [c25858,c25964,c26361,c26473,c26495,c26498,c26556,c26723]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25858,t25858,c25858.box),(f25964,t25964,c25964.box),(f26361,t26361,c26361.box),(f26473,t26473,c26473.box),(f26495,t26495,c26495.box),(f26498,t26498,c26498.box),(f26556,t26556,c26556.box),(f26723,t26723,c26723.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25858 : FifthStrict.CornerKernel.rawCheck f25858 t25858 c25858.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25858 : StrictCut c25858 := physical c25858 f25858 t25858 check25858
theorem check25964 : FifthStrict.CornerKernel.rawCheck f25964 t25964 c25964.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25964 : StrictCut c25964 := physical c25964 f25964 t25964 check25964
theorem check26361 : FifthStrict.CornerKernel.rawCheck f26361 t26361 c26361.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26361 : StrictCut c26361 := physical c26361 f26361 t26361 check26361
theorem check26473 : FifthStrict.CornerKernel.rawCheck f26473 t26473 c26473.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26473 : StrictCut c26473 := physical c26473 f26473 t26473 check26473
theorem check26495 : FifthStrict.CornerKernel.rawCheck f26495 t26495 c26495.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26495 : StrictCut c26495 := physical c26495 f26495 t26495 check26495
theorem check26498 : FifthStrict.CornerKernel.rawCheck f26498 t26498 c26498.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26498 : StrictCut c26498 := physical c26498 f26498 t26498 check26498
theorem check26556 : FifthStrict.CornerKernel.rawCheck f26556 t26556 c26556.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26556 : StrictCut c26556 := physical c26556 f26556 t26556 check26556
theorem check26723 : FifthStrict.CornerKernel.rawCheck f26723 t26723 c26723.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26723 : StrictCut c26723 := physical c26723 f26723 t26723 check26723
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25858
  · exact area25964
  · exact area26361
  · exact area26473
  · exact area26495
  · exact area26498
  · exact area26556
  · exact area26723
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0955
