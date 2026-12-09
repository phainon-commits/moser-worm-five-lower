import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0211
def c30325 : Cut := ⟨30325,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,14148475504056880),(2719696793371278,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f30325 : AnnotatedLeaf := [⟨⟨28345245586269016,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2343564076485074,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16477123799412338,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11517608934051953,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4618761204852022,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8755290436857529,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30325 : CornerProof.Search := (.branch (1,3) .done .done)
def c30375 : Cut := ⟨30375,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f30375 : AnnotatedLeaf := [⟨⟨3311838214886077,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨18627859971632755,[0, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3229395031877056,[0, 9, 2, 7, 10, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5007681336708988,[0, 6, 2, 7, 10, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29012883146496884,[0, 9, 2, 7, 10, 3, 8, 4, 5, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12867936336326173,[0, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t30375 : CornerProof.Search := (.branch (1,1) .done .done)
def c30853 : Cut := ⟨30853,[(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(0,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-2152720621883098,0)]⟩
def f30853 : AnnotatedLeaf := [⟨⟨2866156017847343,[0, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1106853428520590,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18581095980777522,[0, 9, 7, 2, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13945402312936042,[0, 9, 2, 8, 10, 1, 3, 6]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11586324880270306,[0, 9, 2, 8, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23971761417576130,[2, 10, 11, 6, 12, 0, 7]⟩,(.rotate 1 .terminal)⟩]
def t30853 : CornerProof.Search := (.branch (0,0) .done .done)
def c31376 : Cut := ⟨31376,[(62489100142917890,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f31376 : AnnotatedLeaf := [⟨⟨9194681224924664,[0, 2, 3, 11, 5]⟩,.terminal⟩,⟨⟨6366016992294192,[0, 6, 7, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨5426609056350753,[0, 6, 2, 3, 1, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28637091840834796,[0, 6, 7, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17136754812325749,[0, 9, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨5296440111197780,[0, 9, 6, 7, 3, 4]⟩,(.rotate 4 .terminal)⟩]
def t31376 : CornerProof.Search := (.branch (0,0) .done .done)
def c31393 : Cut := ⟨31393,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-1076360310941549,0)]⟩
def f31393 : AnnotatedLeaf := [⟨⟨18693685448477530,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1703362764106332,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8529864315503061,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20814078511659421,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9875407658476306,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12441195339705281,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31393 : CornerProof.Search := (.branch (2,1) .done .done)
def c31438 : Cut := ⟨31438,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31438 : AnnotatedLeaf := [⟨⟨12880514349653464,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19277533689436910,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3689424259042868,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16197056412220743,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1329928390287631,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18683136937286318,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t31438 : CornerProof.Search := (.branch (1,3) .done .done)
def c31554 : Cut := ⟨31554,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-13992684042240132,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f31554 : AnnotatedLeaf := [⟨⟨7403759260690211,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17245845902416311,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9084205115819098,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18160582975485827,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13046089225982537,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7117111557533949,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31554 : CornerProof.Search := (.branch (1,3) .done .done)
def c31679 : Cut := ⟨31679,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31679 : AnnotatedLeaf := [⟨⟨3425825687123285,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4901492865719968,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨9203534932300569,[6, 2, 7, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨10457714649099094,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨37727268475859737,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6341757427825279,[2, 7, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t31679 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c30325,c30375,c30853,c31376,c31393,c31438,c31554,c31679]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30325,t30325,c30325.box),(f30375,t30375,c30375.box),(f30853,t30853,c30853.box),(f31376,t31376,c31376.box),(f31393,t31393,c31393.box),(f31438,t31438,c31438.box),(f31554,t31554,c31554.box),(f31679,t31679,c31679.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30325 : FifthStrict.CornerKernel.rawCheck f30325 t30325 c30325.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30325 : StrictCut c30325 := physical c30325 f30325 t30325 check30325
theorem check30375 : FifthStrict.CornerKernel.rawCheck f30375 t30375 c30375.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30375 : StrictCut c30375 := physical c30375 f30375 t30375 check30375
theorem check30853 : FifthStrict.CornerKernel.rawCheck f30853 t30853 c30853.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30853 : StrictCut c30853 := physical c30853 f30853 t30853 check30853
theorem check31376 : FifthStrict.CornerKernel.rawCheck f31376 t31376 c31376.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31376 : StrictCut c31376 := physical c31376 f31376 t31376 check31376
theorem check31393 : FifthStrict.CornerKernel.rawCheck f31393 t31393 c31393.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31393 : StrictCut c31393 := physical c31393 f31393 t31393 check31393
theorem check31438 : FifthStrict.CornerKernel.rawCheck f31438 t31438 c31438.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31438 : StrictCut c31438 := physical c31438 f31438 t31438 check31438
theorem check31554 : FifthStrict.CornerKernel.rawCheck f31554 t31554 c31554.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31554 : StrictCut c31554 := physical c31554 f31554 t31554 check31554
theorem check31679 : FifthStrict.CornerKernel.rawCheck f31679 t31679 c31679.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31679 : StrictCut c31679 := physical c31679 f31679 t31679 check31679
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30325
  · exact area30375
  · exact area30853
  · exact area31376
  · exact area31393
  · exact area31438
  · exact area31554
  · exact area31679
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0211
