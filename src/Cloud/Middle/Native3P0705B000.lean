import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0705B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-8610882487532389,0)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR00LL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR00LLL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00LLR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR00LR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR00LRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00LRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR00R : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR00RL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 12, 1, 10, 11]⟩,.terminal⟩] .done
def boxR00RR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR00RRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00RRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 9, 3, 10, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done .done))
def boxR01 : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-8610882487532389,0)]
def boxR01L : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR01LL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR01LLL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 10]⟩,.terminal⟩] .done
def boxR01LLR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR01LR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR01LRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 2, 3, 1, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01LRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR01R : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 9, 1, 5, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-8610882487532389,0)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 1, 5, 10]⟩,.terminal⟩] .done
def boxR02R : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 9, 1, 5, 11]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-8610882487532389,0)]
def boxR03L : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 1, 5, 10]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 9, 1, 5, 10, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)
def boxR04 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR04L : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR04LL : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR04LR : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR04LRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR04LRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR04R : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR04RL : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR04RR : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR04RRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def boxR04RRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]
def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 1, 3, 5, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)
def boxR05 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR05L : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR05LL : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 10]⟩,.terminal⟩] .done
def boxR05LR : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 10, 11]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR05RL : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10, 11]⟩,.terminal⟩] .done
def boxR05RR : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR05RRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 9, 1, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done))
def boxR05RRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 9, 3, 5, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-4305441243766195,0)]
def boxR06L : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-4305441243766195,0)]
def boxR06LL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]
def boxR06LLL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]
def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR06LLR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]
def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR06LR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]
def boxR06LRL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]
def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 1, 5, 10]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR06LRR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]
def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 1, 3, 5, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR06R : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-4305441243766195,0)]
def boxR06RL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]
def boxR06RLL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]
def boxR06RLR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]
def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR06RR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]
def boxR06RRL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]
def boxR06RRR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]
def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 3, 5, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LRL,boxR00LRL),(ruleR00RL,boxR00RL),(ruleR00RRL,boxR00RRL),(ruleR00RRR,boxR00RRR),(ruleR01LLL,boxR01LLL),(ruleR01LRL,boxR01LRL),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04LL,boxR04LL),(ruleR04RL,boxR04RL),(ruleR04RRR,boxR04RRR),(ruleR05LL,boxR05LL),(ruleR05LR,boxR05LR),(ruleR05RL,boxR05RL),(ruleR05RRL,boxR05RRL),(ruleR05RRR,boxR05RRR),(ruleR06LLL,boxR06LLL),(ruleR06LLR,boxR06LLR),(ruleR06LRL,boxR06LRL),(ruleR06LRR,boxR06LRR),(ruleR06RLR,boxR06RLR),(ruleR06RRR,boxR06RRR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((705,50,0,0),boxR00),((705,50,1,0),boxR01),((705,50,2,0),boxR02),((705,50,3,0),boxR03),((705,116,0,0),boxR04),((705,116,1,0),boxR05),((705,243,1,0),boxR06)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((705,50,0,0),boxR00LLR),((705,50,1,0),boxR00LRR),((705,50,2,0),boxR01LLR),((705,50,3,0),boxR01LRR),((705,116,0,0),boxR04LRL),((705,116,1,0),boxR04LRR),((705,116,2,0),boxR04RRL),((705,243,0,0),boxR06RLL),((705,243,1,0),boxR06RRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 705 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 705 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 705 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 705 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem exactR00LLR : native3View.lookup (705,50,0,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(705,50,0,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)
theorem exactR00LRR : native3View.lookup (705,50,1,0) = some boxR00LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(705,50,1,0),boxR00LRR,exactR00LRR,hit⟩
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)
theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (705,50,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem exactR01LLR : native3View.lookup (705,50,2,0) = some boxR01LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(705,50,2,0),boxR01LLR,exactR01LLR,hit⟩
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)
theorem exactR01LRR : native3View.lookup (705,50,3,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(705,50,3,0),boxR01LRR,exactR01LRR,hit⟩
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (705,50,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (705,50,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (705,50,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)
theorem exactR04LRL : native3View.lookup (705,116,0,0) = some boxR04LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(705,116,0,0),boxR04LRL,exactR04LRL,hit⟩
theorem exactR04LRR : native3View.lookup (705,116,1,0) = some boxR04LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(705,116,1,0),boxR04LRR,exactR04LRR,hit⟩
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)
theorem exactR04RRL : native3View.lookup (705,116,2,0) = some boxR04RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(705,116,2,0),boxR04RRL,exactR04RRL,hit⟩
theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (705,116,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)
theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)
theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (705,116,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)
theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)
theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right
theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)
theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)
theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right
theorem exactR06RLL : native3View.lookup (705,243,0,0) = some boxR06RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(705,243,0,0),boxR06RLL,exactR06RLL,hit⟩
theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right
theorem exactR06RRL : native3View.lookup (705,243,1,0) = some boxR06RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 8 rfl
theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(705,243,1,0),boxR06RRL,exactR06RRL,hit⟩
theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (705,243,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
end FifthStrict.CloudMiddle.Native3P0705B000
