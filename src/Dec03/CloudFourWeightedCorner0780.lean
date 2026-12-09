import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0780
def c31141 : Cut := ⟨31141,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-19061395350853),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f31141 : AnnotatedLeaf := [⟨⟨10069755060047130,[0, 2, 1, 11, 5, 4, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8264960351635714,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5029275196202304,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30691755624059953,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16329076805194927,[0, 6, 2, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1672771000787906,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t31141 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done)))
def c31446 : Cut := ⟨31446,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-3229080932824647,-1076360310941549)]⟩
def f31446 : AnnotatedLeaf := [⟨⟨7482571677708443,[0, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17439258861107651,[0, 9, 6, 2, 7, 10, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23969095118509777,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10318589603983267,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12145907786908683,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨702170989710111,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩]
def t31446 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done)) .done)
def c31670 : Cut := ⟨31670,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-1076360310941549)]⟩
def f31670 : AnnotatedLeaf := [⟨⟨2375147426698620,[0, 9, 6, 2, 1, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨7385173733690385,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13724640745173332,[2, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19928093283302168,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18270902863727518,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10373635985335909,[6, 2, 10, 1, 11, 12, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t31670 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (0,3) .done .done)) .done))
def c31694 : Cut := ⟨31694,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31694 : AnnotatedLeaf := [⟨⟨4640551137677477,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25991858428393590,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨2938549181234550,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18871970203530983,[6, 2, 7, 10, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11872030058510228,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7742635028581105,[2, 7, 10, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t31694 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (1,3) .done .done))))
def c31758 : Cut := ⟨31758,[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f31758 : AnnotatedLeaf := [⟨⟨1403382172267638,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14093227588468320,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11889485362147570,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨7592222583247086,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34821303920491594,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2257972411305724,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31758 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done .done))))
def c33169 : Cut := ⟨33169,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f33169 : AnnotatedLeaf := [⟨⟨8063374972853187,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3398368213000184,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14065147450582533,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15608194676490385,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16369999881746135,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14552508843255509,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33169 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done (.branch (1,3) .done .done)) .done))
def c33221 : Cut := ⟨33221,[(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33221 : AnnotatedLeaf := [⟨⟨7496747712298712,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14353601867859256,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33997763226666857,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5696566563403169,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5998131773792351,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4514782893907588,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t33221 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) .done .done))))
def c34308 : Cut := ⟨34308,[(66026219018932111,70742377520284405),(0,14148475504056880),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f34308 : AnnotatedLeaf := [⟨⟨1421240566086028,[4, 0, 5, 6, 12, 1, 3]⟩,(.rotate 6 .terminal)⟩,⟨⟨16502297856942552,[2, 12, 1, 3, 10, 11, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8797720046652579,[2, 1, 10, 11, 0]⟩,.terminal⟩,⟨⟨14232634461292144,[11, 5, 6, 12, 1, 7, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8462863579299527,[4, 0, 5, 6, 12, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22640837527655103,[2, 1, 3, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t34308 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done)
def cuts : List Cut := [c31141,c31446,c31670,c31694,c31758,c33169,c33221,c34308]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31141,t31141,c31141.box),(f31446,t31446,c31446.box),(f31670,t31670,c31670.box),(f31694,t31694,c31694.box),(f31758,t31758,c31758.box),(f33169,t33169,c33169.box),(f33221,t33221,c33221.box),(f34308,t34308,c34308.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31141 : FifthStrict.CornerKernel.rawCheck f31141 t31141 c31141.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31141 : StrictCut c31141 := physical c31141 f31141 t31141 check31141
theorem check31446 : FifthStrict.CornerKernel.rawCheck f31446 t31446 c31446.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31446 : StrictCut c31446 := physical c31446 f31446 t31446 check31446
theorem check31670 : FifthStrict.CornerKernel.rawCheck f31670 t31670 c31670.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31670 : StrictCut c31670 := physical c31670 f31670 t31670 check31670
theorem check31694 : FifthStrict.CornerKernel.rawCheck f31694 t31694 c31694.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31694 : StrictCut c31694 := physical c31694 f31694 t31694 check31694
theorem check31758 : FifthStrict.CornerKernel.rawCheck f31758 t31758 c31758.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31758 : StrictCut c31758 := physical c31758 f31758 t31758 check31758
theorem check33169 : FifthStrict.CornerKernel.rawCheck f33169 t33169 c33169.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33169 : StrictCut c33169 := physical c33169 f33169 t33169 check33169
theorem check33221 : FifthStrict.CornerKernel.rawCheck f33221 t33221 c33221.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33221 : StrictCut c33221 := physical c33221 f33221 t33221 check33221
theorem check34308 : FifthStrict.CornerKernel.rawCheck f34308 t34308 c34308.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34308 : StrictCut c34308 := physical c34308 f34308 t34308 check34308
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31141
  · exact area31446
  · exact area31670
  · exact area31694
  · exact area31758
  · exact area33169
  · exact area33221
  · exact area34308
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0780
