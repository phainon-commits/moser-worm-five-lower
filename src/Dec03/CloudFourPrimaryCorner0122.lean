import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0122
def c24263 : Cut := ⟨24263,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f24263 : AnnotatedLeaf := [⟨⟨9754159041537536,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨17400245242763008,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨33486795152001024,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨3176586317216768,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨8239808284409600,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩]
def t24263 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done .done) .done))
def c365 : Cut := ⟨365,[(61310060517579817,63668139768255964),(86659412462348393,87101552321850170),(0,3537118876014220),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f365 : AnnotatedLeaf := [⟨⟨28320654977073920,[10, 1, 3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨926209669150720,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩,⟨⟨7908720826025472,[1, 3, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20075972206506240,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5689379436932608,[9, 2, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9136656922238976,[1, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t365 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) (.branch (2,0) .done .done) .done))
def c716 : Cut := ⟨716,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6647274138898071),(6799241983428195,8159090380113834),(-10248209006331385,-9687242798473938),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def f716 : AnnotatedLeaf := [⟨⟨19614838190186240,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15678649561922816,[12, 0, 9, 8, 10, 1, 6]⟩,.terminal⟩,⟨⟨10864962805829888,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨943301497582080,[6, 12, 0, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨461605023338496,[4, 12, 0, 7, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24494236959068416,[10, 1, 3, 6, 12, 0, 9, 7, 2, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t716 : CornerProof.Search := (.branch (0,0) .done (.branch (2,1) .done (.branch (2,3) .done .done)))
def c1098 : Cut := ⟨1098,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,339962099171409),(-2152720621883098,-1076360310941549)]⟩
def f1098 : AnnotatedLeaf := [⟨⟨10484627965673984,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11591505594780672,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30653101150054400,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4995350470734848,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨9577378866841344,[6, 2, 10, 1, 11, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4755629989842688,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩]
def t1098 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def c1133 : Cut := ⟨1133,[(60720540704910780,61015300611245298),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f1133 : AnnotatedLeaf := [⟨⟨10140720560344064,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26030129133354496,[5, 0, 6, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6707504248753664,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨13420119015206144,[0, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1507106160183040,[2, 1, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14252014920086528,[0, 2, 1, 4, 5]⟩,.terminal⟩]
def t1133 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,1) .done .done) .done))
def c1134 : Cut := ⟨1134,[(60720540704910780,61015300611245298),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f1134 : AnnotatedLeaf := [⟨⟨10140720560344064,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26030129133354496,[5, 0, 6, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6707504248753664,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨13420119015206144,[0, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1507106160183040,[2, 1, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14252014920086528,[0, 2, 1, 4, 5]⟩,.terminal⟩]
def t1134 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,1) .done .done) .done))
def c1137 : Cut := ⟨1137,[(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1137 : AnnotatedLeaf := [⟨⟨10140720560344064,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26030129133354496,[5, 0, 6, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6707504248753664,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨13420119015206144,[0, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1507106160183040,[2, 1, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14252014920086528,[0, 2, 1, 4, 5]⟩,.terminal⟩]
def t1137 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,1) .done .done) .done))
def c1992 : Cut := ⟨1992,[(71921417145622478,72510936958291515),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-11558711371827934),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1111856602340572)]⟩
def f1992 : AnnotatedLeaf := [⟨⟨7820815274841344,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3262766634194688,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2604467273883136,[7, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21107306911043072,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨31548080842364160,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5714157101601536,[7, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩]
def t1992 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))
def cuts : List Cut := [c24263,c365,c716,c1098,c1133,c1134,c1137,c1992]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f24263,t24263,c24263.box),(f365,t365,c365.box),(f716,t716,c716.box),(f1098,t1098,c1098.box),(f1133,t1133,c1133.box),(f1134,t1134,c1134.box),(f1137,t1137,c1137.box),(f1992,t1992,c1992.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check24263 : FifthStrict.CornerKernel.rawCheck f24263 t24263 c24263.box = true := check_of_batch batchCheckOK 0 rfl
theorem area24263 : StrictCut c24263 := physical c24263 f24263 t24263 check24263
theorem check365 : FifthStrict.CornerKernel.rawCheck f365 t365 c365.box = true := check_of_batch batchCheckOK 1 rfl
theorem area365 : StrictCut c365 := physical c365 f365 t365 check365
theorem check716 : FifthStrict.CornerKernel.rawCheck f716 t716 c716.box = true := check_of_batch batchCheckOK 2 rfl
theorem area716 : StrictCut c716 := physical c716 f716 t716 check716
theorem check1098 : FifthStrict.CornerKernel.rawCheck f1098 t1098 c1098.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1098 : StrictCut c1098 := physical c1098 f1098 t1098 check1098
theorem check1133 : FifthStrict.CornerKernel.rawCheck f1133 t1133 c1133.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1133 : StrictCut c1133 := physical c1133 f1133 t1133 check1133
theorem check1134 : FifthStrict.CornerKernel.rawCheck f1134 t1134 c1134.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1134 : StrictCut c1134 := physical c1134 f1134 t1134 check1134
theorem check1137 : FifthStrict.CornerKernel.rawCheck f1137 t1137 c1137.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1137 : StrictCut c1137 := physical c1137 f1137 t1137 check1137
theorem check1992 : FifthStrict.CornerKernel.rawCheck f1992 t1992 c1992.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1992 : StrictCut c1992 := physical c1992 f1992 t1992 check1992
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area24263
  · exact area365
  · exact area716
  · exact area1098
  · exact area1133
  · exact area1134
  · exact area1137
  · exact area1992
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0122
