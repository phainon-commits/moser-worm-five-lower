import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0111
def c631 : Cut := ⟨631,[(0,589519812669036),(120262041784483484,121146321503487039),(7074237752028440,8842797190035550),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3059658892542687),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]⟩
def f631 : AnnotatedLeaf := [⟨⟨18951117172065536,[6, 4, 7, 0, 2, 5, 10, 1]⟩,.terminal⟩,⟨⟨24840582379057664,[4, 0, 9, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14288135289243392,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨13977759197561344,[2, 5, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t631 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)
def c644 : Cut := ⟨644,[(5305678314021329,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f644 : AnnotatedLeaf := [⟨⟨22714961775454976,[7, 0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨41158752117671936,[7, 0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨2104316980384512,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨6079563164416512,[7, 0, 8, 1, 6, 4]⟩,.terminal⟩]
def t644 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
def c662 : Cut := ⟨662,[(0,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(6799241983428195,8159090380113834),(7534522176590839,8072702332061613),(-2719696793371279,0),(0,2152720621883097)]⟩
def f662 : AnnotatedLeaf := [⟨⟨53873508848129280,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14570197218508800,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3483008455831296,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨130879515458560,[0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t662 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) .done .done)))
def c762 : Cut := ⟨762,[(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-538180155470775,0)]⟩
def f762 : AnnotatedLeaf := [⟨⟨151042195490304,[4, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨13960426099974400,[2, 3, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨26753764625906688,[0, 2, 10, 3, 1, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31192361116556544,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩]
def t762 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))
def c882 : Cut := ⟨882,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-269090077735388,0)]⟩
def f882 : AnnotatedLeaf := [⟨⟨23676350956641536,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21714205195192064,[5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16574339496372992,[7, 1, 3, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10092698389721344,[10, 1, 8, 4, 12, 0, 6, 2]⟩,.terminal⟩]
def t882 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done)))
def c1114 : Cut := ⟨1114,[(66026219018932111,66615738831601147),(336026293221350912,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-5919981710178518,-5650891632443131),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f1114 : AnnotatedLeaf := [⟨⟨7890984491096832,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2714296318395392,[6, 2, 1, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨56393016526516480,[6, 2, 7, 1, 3, 8, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5059296701919232,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def t1114 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done)
def c1116 : Cut := ⟨1116,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-6188618905935376,-4305441243766195),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f1116 : AnnotatedLeaf := [⟨⟨7890984491096832,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2714296318395392,[6, 2, 1, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨56393016526516480,[6, 2, 7, 1, 3, 8, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5059296701919232,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def t1116 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def c1135 : Cut := ⟨1135,[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4574531321501583),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f1135 : AnnotatedLeaf := [⟨⟨18711380515108608,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17028485165623552,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨8247630228925696,[2, 1, 4, 5, 0, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨28070098128270080,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t1135 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) .done (.branch (0,1) .done .done)))
def cuts : List Cut := [c631,c644,c662,c762,c882,c1114,c1116,c1135]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f631,t631,c631.box),(f644,t644,c644.box),(f662,t662,c662.box),(f762,t762,c762.box),(f882,t882,c882.box),(f1114,t1114,c1114.box),(f1116,t1116,c1116.box),(f1135,t1135,c1135.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check631 : FifthStrict.CornerKernel.rawCheck f631 t631 c631.box = true := check_of_batch batchCheckOK 0 rfl
theorem area631 : StrictCut c631 := physical c631 f631 t631 check631
theorem check644 : FifthStrict.CornerKernel.rawCheck f644 t644 c644.box = true := check_of_batch batchCheckOK 1 rfl
theorem area644 : StrictCut c644 := physical c644 f644 t644 check644
theorem check662 : FifthStrict.CornerKernel.rawCheck f662 t662 c662.box = true := check_of_batch batchCheckOK 2 rfl
theorem area662 : StrictCut c662 := physical c662 f662 t662 check662
theorem check762 : FifthStrict.CornerKernel.rawCheck f762 t762 c762.box = true := check_of_batch batchCheckOK 3 rfl
theorem area762 : StrictCut c762 := physical c762 f762 t762 check762
theorem check882 : FifthStrict.CornerKernel.rawCheck f882 t882 c882.box = true := check_of_batch batchCheckOK 4 rfl
theorem area882 : StrictCut c882 := physical c882 f882 t882 check882
theorem check1114 : FifthStrict.CornerKernel.rawCheck f1114 t1114 c1114.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1114 : StrictCut c1114 := physical c1114 f1114 t1114 check1114
theorem check1116 : FifthStrict.CornerKernel.rawCheck f1116 t1116 c1116.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1116 : StrictCut c1116 := physical c1116 f1116 t1116 check1116
theorem check1135 : FifthStrict.CornerKernel.rawCheck f1135 t1135 c1135.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1135 : StrictCut c1135 := physical c1135 f1135 t1135 check1135
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area631
  · exact area644
  · exact area662
  · exact area762
  · exact area882
  · exact area1114
  · exact area1116
  · exact area1135
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0111
